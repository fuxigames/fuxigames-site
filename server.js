// Fuxi Games server for Cloudflare: serves the website and runs online Tessera games.
// Made by build-site.py from online/server.js and the rules in index.html. Edit those, not the built copy.
import {DurableObject} from 'cloudflare:workers';

const WAIT=4000;            // quick match: the longest anyone waits for other players
const GRACE=1500;           // extra time for a move that is already on its way
const EMPTY=30*60e3;        // a room nobody is connected to is deleted after this
const CODE_CH='ABCDEFGHJKLMNPQRSTUVWXYZ';

const BOTS=['Mira','Otto','Juno'];
const TILES=[];
for(let d=0;d<2;d++)for(let c=0;c<4;c++)for(let n=1;n<=13;n++)TILES.push({n,c});
TILES.push({n:0,c:-1},{n:0,c:-1});
const T=i=>TILES[i], isJ=i=>TILES[i].n===0, val=i=>isJ(i)?30:TILES[i].n;
const $=id=>document.getElementById(id);
const sum=a=>a.reduce((x,y)=>x+y,0);

/* ---------- rules ---------- */
function analyze(set){
  const n=set.length, js=set.filter(isJ), ns=set.filter(i=>!isJ(i));
  if(n>=3&&ns.length){
    const c=T(ns[0]).c, nums=ns.map(i=>T(i).n);
    if(ns.every(i=>T(i).c===c)&&new Set(nums).size===nums.length){
      const mn=Math.min(...nums),mx=Math.max(...nums);
      if(n<=13&&mx-mn+1<=n){
        const s=Math.min(mn,14-n),byN={},jq=[...js],order=[];let value=0;
        ns.forEach(i=>byN[T(i).n]=i);
        for(let k=s;k<s+n;k++){order.push(byN[k]??jq.shift());value+=k}
        return{ok:true,type:'run',value,order};
      }
    }
    if(n<=4){
      const num=T(ns[0]).n, cs=ns.map(i=>T(i).c);
      if(ns.every(i=>T(i).n===num)&&new Set(cs).size===cs.length)
        return{ok:true,type:'group',value:num*n,order:[...ns].sort((a,b)=>T(a).c-T(b).c).concat(js)};
    }
  }
  return{ok:false,value:0,order:[...set].sort((a,b)=>(isJ(a)-isJ(b))||T(a).c-T(b).c||T(a).n-T(b).n)};
}

/* ---------- solver (used by bots and hints) ---------- */
// must: tiles that have to be used (tiles already on the table when rearranging)
function findSets(rack,melded,limit,must){
  const ns=rack.filter(i=>!isJ(i)).sort((a,b)=>T(a).c-T(b).c||T(a).n-T(b).n);
  const js=rack.filter(isJ).sort((a,b)=>(must&&must.has(a)?1:0)-(must&&must.has(b)?1:0)), used=new Uint8Array(ns.length), cur=[];
  let best=null,bestScore=0,nodes=0;
  const score=()=>{
    if(must){if(js.some(j=>must.has(j)))return 0;let c=0;for(const s of cur)for(const i of s)if(!must.has(i))c+=isJ(i)?.5:1;return c}
    let cnt=0,v=0,j=0;for(const s of cur){cnt+=s.length;v+=analyze(s).value;j+=s.filter(isJ).length}
    if(!melded&&v<30)return 0;return cnt*100+v-j*120};
  const rec=i=>{
    if(++nodes>limit)return;
    while(i<ns.length&&used[i])i++;
    if(i>=ns.length){const s=score();if(s>bestScore){bestScore=s;best=cur.map(x=>[...x])}return}
    const t=T(ns[i]);used[i]=1;
    // runs starting at this tile
    {const run=[ns[i]],took=[],jt=[];let k=t.n+1;
      while(run.length<13&&k<=14){
        let f=-1;
        if(k<=13)for(let j=i+1;j<ns.length;j++)if(!used[j]&&T(ns[j]).c===t.c&&T(ns[j]).n===k){f=j;break}
        if(f>=0){used[f]=1;took.push(f);run.push(ns[f])}
        else if(js.length){const jk=js.pop();jt.push(jk);run.push(jk)}
        else break;
        k++;
        if(run.length>=3&&analyze(run).ok){cur.push([...run]);rec(i+1);cur.pop()}
      }
      took.forEach(j=>used[j]=0);while(jt.length)js.push(jt.pop());
    }
    // groups with this tile
    {const others=[];
      for(let c=0;c<4;c++){if(c===t.c)continue;for(let j=i+1;j<ns.length;j++)if(!used[j]&&T(ns[j]).n===t.n&&T(ns[j]).c===c){others.push(j);break}}
      for(let m=0;m<(1<<others.length);m++){
        const pick=others.filter((_,b)=>m>>b&1);
        for(let jn=0;jn<=Math.min(js.length,2);jn++){
          const size=1+pick.length+jn;if(size<3||size>4)continue;
          const jt=js.splice(js.length-jn,jn);pick.forEach(j=>used[j]=1);
          cur.push([ns[i],...pick.map(j=>ns[j]),...jt]);rec(i+1);cur.pop();
          pick.forEach(j=>used[j]=0);js.push(...jt);
        }
      }
    }
    if(!must||!must.has(ns[i]))rec(i+1); // leave this tile in the rack
    used[i]=0;
  };
  rec(0);
  return best?{sets:best,score:bestScore}:null;
}

function botPlan(rack,table,melded,diff){
  const r=[...rack],t=table.map(s=>[...s]);
  const limit={easy:400,normal:6000,hard:25000}[diff]||6000;
  const take=id=>r.splice(r.indexOf(id),1);
  const sol=findSets(r,melded,limit);
  if(sol)for(const s of sol.sets){t.push(s);s.forEach(take)}
  if(melded){
    const extend=()=>{let ch=true,any=false;while(ch){ch=false;
      for(const id of [...r]){
        if(isJ(id)&&r.some(x=>!isJ(x)))continue;
        const s=t.find(s=>analyze([...s,id]).ok);
        if(s){s.push(id);take(id);ch=any=true}
      }}return any};
    extend();
    if(diff==='hard'){
      let ch=true;
      while(ch&&r.length>1){ch=false;
        const plain=r.filter(x=>!isJ(x));
        outer:for(const s of t){
          for(const f of s){
            const rest=s.filter(x=>x!==f);
            if(!analyze(rest).ok)continue;
            for(let a=0;a<plain.length;a++)for(let b=a+1;b<plain.length;b++){
              const ns=[plain[a],plain[b],f];
              if(analyze(ns).ok){s.splice(s.indexOf(f),1);t.push(ns);take(plain[a]);take(plain[b]);ch=true;break outer}
            }
          }
        }
        if(ch)extend();
      }
    }
  }
  if(melded&&diff!=='easy'&&r.length){
    // try reworking the whole table together with the rack
    const tt=table.flat(),must=new Set(tt);
    const sol=findSets([...tt,...rack],true,diff==='hard'?60000:15000,must);
    if(sol&&sol.score>rack.length-r.length){
      const on=new Set(sol.sets.flat());
      return{table:sol.sets,rack:rack.filter(i=>!on.has(i))};
    }
  }
  if(r.length===rack.length)return null;
  if(t.some(s=>!analyze(s).ok))return null;
  return{table:t.filter(s=>s.length),rack:r};
}

let shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a};
const clone=o=>JSON.parse(JSON.stringify(o));
// complete sets of 3 or more in a rack: groups for 'n' (7 7 7), runs for 'c' (7 8 9). Jokers are left for the player to place
function readySets(rack,m){
  const out=[],plain=rack.filter(i=>!isJ(i));
  if(m==='n')for(let n=1;n<=13;n++){
    const a=[],b=[];
    plain.filter(i=>T(i).n===n).sort((x,y)=>T(x).c-T(y).c).forEach(i=>(a.some(j=>T(j).c===T(i).c)?b:a).push(i));
    if(a.length===4&&b.length===2)b.push(a.splice(a.findIndex(i=>!b.some(j=>T(j).c===T(i).c)),1)[0]); // 4+2 makes two sets of 3
    for(const g of[a,b])if(g.length>=3)out.push(g);
  }else for(let c=0;c<4;c++){
    const left=plain.filter(i=>T(i).c===c).sort((x,y)=>T(x).n-T(y).n);
    for(;;){
      let best=[],run=[];
      for(const i of left){
        const d=run.length?T(i).n-T(run[run.length-1]).n:1;
        if(d===0)continue;
        if(d>1)run=[];
        run.push(i);if(run.length>best.length)best=[...run];
      }
      if(best.length<3)break;
      best.forEach(i=>left.splice(left.indexOf(i),1));
      // a spare tile in the middle can turn one long run into two: 3 4 5 5 6 7
      const k=best.findIndex((x,p)=>p>=2&&p<=best.length-3&&left.some(i=>T(i).n===T(x).n));
      if(k>0){const i=left.findIndex(i=>T(i).n===T(best[k]).n);out.push(best.slice(0,k+1));best=[left.splice(i,1)[0],...best.slice(k+1)]}
      out.push(best);
    }
  }
  return out;
}
// sorts a rack in place: complete sets first, then the other tiles, jokers last
function sortIds(r,m){ // the sort's own kind of set goes first, then the other kind from what is left
  r.sort((a,b)=>(isJ(a)-isJ(b))||(m==='n'?T(a).n-T(b).n||T(a).c-T(b).c:T(a).c-T(b).c||T(a).n-T(b).n));
  const sets=readySets(r,m).flat(),on=new Set(sets);
  for(const s of readySets(r.filter(i=>!on.has(i)),m==='n'?'c':'n')){sets.push(...s);s.forEach(i=>on.add(i))}
  r.splice(0,r.length,...sets,...r.filter(i=>!on.has(i)));
  return r;
}
/* ---------- turn logic (pure: works on a state object, used by local and online games) ---------- */
function dealState(st){
  const pool=shuffle(TILES.map((_,i)=>i));
  st.players.forEach(p=>{p.rack=sortIds(pool.splice(0,14),'c');p.melded=false;p.awayCount=0;p.strikes=0;p.away=false});
  st.table=[];st.pool=pool;st.passes=0;st.over=null;st.recent=[];st.log=[];st.lobby=false;st.last=null;
  st.round=(st.round||0)+1;st.cur=(st.round-1)%st.players.length;
  startTurn(st);
}
function startTurn(st){
  st.turnId=(st.turnId||0)+1;st.turnStart=Date.now();
  st.start={table:clone(st.table),rack:[...st.players[st.cur].rack]};
}
function note(st,e,ids){
  const k=Math.max(1,st.players.length-1);
  st.recent=[...(st.recent||[]),ids||[]].slice(-k);
  st.log=[...(st.log||[]),e].slice(-k);
  st.last={...e,turnId:st.turnId};
}
function advance(st){
  if(st.passes>=st.players.length)return endState(st,null);
  st.cur=(st.cur+1)%st.players.length;startTurn(st);
}
function endState(st,w){
  const vals=st.players.map(p=>sum(p.rack.map(val)));
  if(w==null)w=vals.indexOf(Math.min(...vals));
  const deltas=vals.map((v,i)=>i===w?sum(vals)-2*v:-v);
  st.players.forEach((p,i)=>p.score+=deltas[i]);
  st.over={w,vals,deltas,blocked:st.players[w].rack.length>0,id:Math.random().toString(36).slice(2,10)};st.turnId++;
}
function playTurn(st,i,table,rack){
  const keep=new Set(rack),pl=st.start.rack.filter(x=>!keep.has(x));
  st.table=table.map(s=>analyze(s).order);st.players[i].rack=rack;st.players[i].melded=true;st.passes=0;
  note(st,{i,k:'played',n:pl.length},pl);
  if(!rack.length)return endState(st,i);
  advance(st);
}
function drawTurn(st,i,timeout){
  st.table=clone(st.start.table);st.players[i].rack=[...st.start.rack];
  let t=null;
  if(st.pool.length){t=st.pool.pop();st.players[i].rack.push(t);st.passes=0}else st.passes++;
  const p=st.players[i];
  if(timeout){p.strikes=(p.strikes||0)+1;if(p.strikes>=2&&!p.away){p.away=true;p.awayCount=(p.awayCount||0)+1}}
  note(st,{i,k:timeout?'timeout':t==null?'passed':'drew',a:!!p.away&&!timeout},[]);
  advance(st);return t;
}
function botStep(st){
  const i=st.cur,p=st.players[i],plan=botPlan(p.rack,st.table,p.melded,st.diff);
  if(plan){playTurn(st,i,plan.table,plan.rack);if(p.away&&st.last)st.last.a=st.log[st.log.length-1].a=true}
  else drawTurn(st,i);
}

shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=crypto.getRandomValues(new Uint32Array(1))[0]%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};

const okKey=k=>typeof k==='string'&&/^[a-z0-9]{16,40}$/.test(k);
const okTimer=t=>[30,45,60].includes(t)?t:45;
const okDiff=d=>['easy','normal','hard'].includes(d)?d:'normal';
const cleanName=n=>String(n??'').replace(/[^\p{L}\p{N} .'_-]/gu,'').replace(/\s+/g,' ').trim().slice(0,16);
const okTiles=a=>Array.isArray(a)&&a.length<=106&&a.every(x=>Number.isInteger(x)&&x>=0&&x<TILES.length);
const isAuto=p=>p.bot||p.away;
const person=(key,name='')=>({key,name,bot:false,score:0,rack:[],melded:false});
function addBot(players){
  const name=BOTS.find(n=>!players.some(p=>p.bot&&p.name===n))||'Computer';
  return{key:null,name,bot:true,score:0,rack:[],melded:false};
}
const newRoom=o=>({lobby:true,round:0,turnId:0,table:[],pool:[],cur:0,over:null,recent:[],log:[],timer:45,diff:'normal',emptyAt:Date.now(),...o});

// is this table a legal result of the turn? returns an explanation when it is not
function refuse(st,table){
  if(!Array.isArray(table)||table.length>40||!table.every(okTiles))return'That move was not valid.';
  const p=st.players[st.cur],all=table.flat(),on=new Set(all),old=st.start.table.flat(),rack=new Set(st.start.rack),before=new Set(old);
  if(on.size!==all.length||!old.every(i=>on.has(i))||!all.every(i=>before.has(i)||rack.has(i))||all.length<=old.length)return'That move was not valid.';
  if(!table.every(s=>analyze(s).ok))return'Every set on the table must be a valid run or group.';
  if(!p.melded){
    const sig=s=>[...s].sort((a,b)=>a-b).join(),olds=new Set(st.start.table.map(sig));
    const fresh=table.filter(s=>s.every(i=>rack.has(i)));
    if(table.some(s=>!s.every(i=>rack.has(i))&&!olds.has(sig(s))))return'Until your first play is down, you can only build new sets from your own tiles.';
    if(sum(fresh.map(s=>analyze(s).value))<30)return'Your first play must add up to at least 30 points.';
  }
  return'';
}

/* ---------- one game room ---------- */
export class Room extends DurableObject{
  constructor(ctx,env){
    super(ctx,env);this.st=null;this.rate=new Map();
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping','pong'));
    ctx.blockConcurrencyWhile(async()=>{this.st=(await ctx.storage.get('st'))||null});
  }
  // called by the worker and by quick match; false when the code is taken
  async open(o){
    if(this.st)return false;
    const players=(o.keys||[]).map(k=>person(k));
    while(o.quick&&players.length<o.seats)players.push(addBot(players));
    this.st=newRoom({players,quick:!!o.quick,startBy:o.quick?Date.now()+5000:0});
    await this.save();return true;
  }
  async fetch(){
    const[client,server]=Object.values(new WebSocketPair());
    this.ctx.acceptWebSocket(server);
    return new Response(null,{status:101,webSocket:client});
  }
  keyOf(ws){return(ws.deserializeAttachment()||{}).key||null}
  present(){const s=new Set();for(const ws of this.ctx.getWebSockets())if(ws.readyState===1){const k=this.keyOf(ws);if(k)s.add(k)}return s}
  send(ws,o){try{ws.send(JSON.stringify(o))}catch(e){}}
  view(seat,here){ // what one player may see: never the pool or anyone else's tiles
    const st=this.st;
    return{t:'st',you:seat,now:Date.now(),quick:st.quick,s:{
      lobby:st.lobby,round:st.round,turnId:st.turnId,turnStart:st.turnStart,table:st.table,pool:st.pool.length,cur:st.cur,over:st.over,
      recent:st.recent,log:st.log,last:st.last,timer:st.timer,diff:st.diff,host:'p'+st.players.findIndex(p=>!p.bot),
      start:{table:st.start?st.start.table:[],rack:st.start&&st.cur===seat?st.start.rack:[]},
      players:st.players.map((p,i)=>({uid:'p'+i,name:p.name,bot:p.bot,score:p.score,melded:p.melded,away:!!p.away,strikes:p.strikes||0,awayCount:p.awayCount||0,
        off:!p.bot&&!here.has(p.key),rack:i===seat?p.rack:p.rack.length}))}};
  }
  // saves, shows everyone the new state, and sets the clock for whatever happens next
  async save(extra){
    const st=this.st,here=this.present();
    const anyone=st.players.some(p=>!p.bot&&here.has(p.key));
    if(anyone){if(st.emptyAt){st.emptyAt=0;if(!st.lobby&&!st.over)st.turnStart=Date.now()}}else if(!st.emptyAt)st.emptyAt=Date.now();
    let due=0;
    if(st.quick&&st.lobby)due=st.startBy;
    else if(!anyone)due=st.emptyAt+EMPTY;
    else if(!st.lobby&&!st.over)due=isAuto(st.players[st.cur])?Date.now()+900+Math.random()*600:st.turnStart+st.timer*1000+GRACE;
    await this.ctx.storage.put('st',st);
    if(due)await this.ctx.storage.setAlarm(Math.max(due,Date.now()+50));else await this.ctx.storage.deleteAlarm();
    for(const ws of this.ctx.getWebSockets()){
      const k=this.keyOf(ws),seat=k?st.players.findIndex(p=>p.key===k):-1;
      if(seat>=0)this.send(ws,{...this.view(seat,here),...(extra&&extra.seat===seat?extra.o:{}),...(extra&&extra.all&&extra.not!==seat?{say:extra.all}:{})});
    }
  }
  async close(){
    for(const ws of this.ctx.getWebSockets())try{ws.close(4004,'closed')}catch(e){}
    this.st=null;await this.ctx.storage.deleteAlarm();await this.ctx.storage.deleteAll();
  }
  async deal(){ // before the first round, people who are not here are replaced; later the computer plays for them until they return
    const st=this.st,here=this.present();
    st.players=st.players.filter(p=>p.bot||here.has(p.key)||st.quick||st.round);
    if(!st.round)st.players.forEach((p,i)=>{if(!p.bot&&!here.has(p.key)){st.players[i]={...addBot(st.players),score:p.score}}});
    if(!st.players.some(p=>!p.bot))return this.close();
    dealState(st);
    st.players.forEach(p=>{if(!p.bot&&!here.has(p.key))p.away=true});
    await this.save();
  }
  async alarm(){
    const st=this.st;if(!st)return;
    const here=this.present(),now=Date.now();
    if(st.quick&&st.lobby)return this.deal();
    if(!st.players.some(p=>!p.bot&&here.has(p.key))){if(st.emptyAt&&now-st.emptyAt>=EMPTY-1000)return this.close();return this.save()}
    if(st.lobby||st.over)return;
    const i=st.cur,p=st.players[i];
    if(isAuto(p)){botStep(st);return this.save()}
    if(now<st.turnStart+st.timer*1000+GRACE-200)return this.save();
    const t=drawTurn(st,i,true);
    return this.save({seat:i,o:{drew:t,late:true}});
  }
  async webSocketMessage(ws,raw){
    const now=Date.now(),r=this.rate.get(ws)||{n:0,t:now};
    if(now-r.t>10e3){r.n=0;r.t=now}
    this.rate.set(ws,r);
    if(++r.n>80||typeof raw!=='string'||raw.length>4000)return ws.close(4008,'too much');
    let m;try{m=JSON.parse(raw)}catch(e){return}
    if(!m||typeof m!=='object')return;
    const st=this.st;
    if(!st){this.send(ws,{t:'gone'});return ws.close(4004,'no room')}
    if(m.t==='hi')return this.hello(ws,m);
    const key=this.keyOf(ws),i=key?st.players.findIndex(p=>p.key===key):-1;if(i<0)return;
    const p=st.players[i],host=i===st.players.findIndex(p=>!p.bot),mine=!st.lobby&&!st.over&&st.cur===i&&m.turnId===st.turnId&&!p.away;
    if(m.t==='leave')return this.leave(ws,i);
    if(m.t==='play'){
      const why=mine?refuse(st,m.table):'Your time ran out before the move arrived.';
      if(why)return this.send(ws,{...this.view(i,this.present()),no:why});
      const used=new Set(m.table.flat());p.strikes=0;
      playTurn(st,i,m.table,st.start.rack.filter(x=>!used.has(x)));return this.save();
    }
    if(m.t==='draw'){
      if(!mine)return this.send(ws,{...this.view(i,this.present()),no:'Your time ran out before the move arrived.'});
      p.strikes=0;return this.save({seat:i,o:{drew:drawTurn(st,i)}});
    }
    if(m.t==='live'){ // the others see tiles being moved during a turn
      if(!mine||!Array.isArray(m.table)||m.table.length>60||!m.table.every(okTiles))return;
      const ok=new Set([...st.start.table.flat(),...st.start.rack]),all=m.table.flat();
      if(new Set(all).size!==all.length||!all.every(x=>ok.has(x)))return;
      for(const o of this.ctx.getWebSockets())if(o!==ws&&this.keyOf(o))this.send(o,{t:'live',turnId:st.turnId,table:m.table});
      return;
    }
    if(m.t==='back'&&p.away){p.away=false;p.strikes=0;if(st.cur===i)st.turnStart=now;return this.save()}
    if(m.t==='next'&&st.over&&m.round===st.round)return this.deal();
    if(!st.lobby||st.quick)return;
    if(m.t==='name'){p.name=cleanName(m.name);return this.save()}
    if(!host)return;
    if(m.t==='opt'){st.timer=okTimer(m.timer??st.timer);st.diff=okDiff(m.diff??st.diff);return this.save()}
    if(m.t==='addbot'&&st.players.length<4){st.players.push(addBot(st.players));return this.save()}
    if(m.t==='rmbot'&&st.players[m.i]?.bot){st.players.splice(m.i,1);return this.save()}
    if(m.t==='start'){
      const here=this.present();
      if(st.players.filter(p=>p.bot||here.has(p.key)).length>=2)return this.deal();
    }
  }
  async hello(ws,m){
    const st=this.st;if(!okKey(m.key)||this.keyOf(ws))return;
    if(!st.players.some(p=>p.key===m.key)){
      if(st.quick||!st.lobby){this.send(ws,{t:'gone',why:'That game has already started.'});return ws.close(4004,'started')}
      if(st.players.length>=4){this.send(ws,{t:'gone',why:'That room is full.'});return ws.close(4004,'full')}
      st.players.push(person(m.key,cleanName(m.name)));
    }
    for(const o of this.ctx.getWebSockets())if(o!==ws&&this.keyOf(o)===m.key){o.serializeAttachment({});try{o.close(4001,'elsewhere')}catch(e){}}
    ws.serializeAttachment({key:m.key});
    if(st.quick&&st.lobby){const here=this.present();if(st.players.every(p=>p.bot||here.has(p.key)))return this.deal()}
    return this.save();
  }
  async leave(ws,i){
    const st=this.st,who=st.players[i].name||'Player '+(i+1);
    ws.serializeAttachment({});try{ws.close(4000,'bye')}catch(e){}
    if(st.lobby&&!st.quick)st.players.splice(i,1);
    else{const b=addBot(st.players);Object.assign(st.players[i],{key:null,bot:true,away:false,name:b.name})}
    if(!st.players.some(p=>!p.bot))return this.close();
    return this.save({all:st.lobby?'':`${who} left, so the computer takes over as ${st.players[i].name}.`});
  }
  async webSocketClose(ws){this.rate.delete(ws);const k=this.keyOf(ws);ws.serializeAttachment({});try{ws.close()}catch(e){}if(k&&this.st)await this.save()}
  async webSocketError(ws){return this.webSocketClose(ws)}
}

/* ---------- quick match: groups people who press the button within a few seconds of each other ---------- */
export class Lobby extends DurableObject{
  queues={};
  async find(key,seats){
    const q=this.queues[seats]||(this.queues[seats]={wait:[],timer:0});
    const twin=q.wait.findIndex(w=>w.key===key);if(twin>=0)q.wait.splice(twin,1)[0].done(null);
    return new Promise(done=>{
      q.wait.push({key,done});
      if(q.wait.length>=seats)this.seat(seats);
      else if(q.wait.length===1){clearTimeout(q.timer);q.timer=setTimeout(()=>this.seat(seats),WAIT)}
    });
  }
  async seat(seats){
    const q=this.queues[seats],group=q.wait.splice(0,seats);clearTimeout(q.timer);
    if(group.length<2)return group.forEach(w=>w.done(null)); // nobody else: the player's own page starts a computer game
    let code=null;try{code=await openRoom(this.env,{quick:true,seats,keys:group.map(w=>w.key)})}catch(e){}
    group.forEach(w=>w.done(code));
  }
}

async function openRoom(env,o){
  for(let n=0;n<8;n++){
    const code=[...crypto.getRandomValues(new Uint32Array(4))].map(x=>CODE_CH[x%CODE_CH.length]).join('');
    if(await env.ROOMS.get(env.ROOMS.idFromName(code)).open(o))return code;
  }
  return null;
}

export default{
  async fetch(req,env){
    const url=new URL(req.url),say=(o,status=200)=>Response.json(o,{status,headers:{'cache-control':'no-store'}});
    if(!url.pathname.startsWith('/api/'))return env.ASSETS.fetch(req);
    const from=req.headers.get('origin');
    if(!from||new URL(from).host!==url.host)return say({error:'not allowed'},403);
    const room=url.pathname.match(/^\/api\/room\/([A-Z]{4})$/);
    if(room&&req.headers.get('upgrade')==='websocket')return env.ROOMS.get(env.ROOMS.idFromName(room[1])).fetch(req);
    if(req.method==='POST'&&url.pathname==='/api/room')return say({code:await openRoom(env,{})});
    if(req.method==='POST'&&url.pathname==='/api/match'){
      let b={};try{b=await req.json()}catch(e){}
      if(!okKey(b.key)||![2,3,4].includes(b.seats))return say({error:'bad request'},400);
      return say({code:await env.LOBBY.get(env.LOBBY.idFromName('main')).find(b.key,b.seats)});
    }
    return say({error:'not found'},404);
  }
};
