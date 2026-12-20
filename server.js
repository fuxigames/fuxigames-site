// Fuxi Games server for Cloudflare: serves the website and runs online games of Tessera, Cruce, Dominoes, Backgammon, Hearts, Cribbage, Șeptică, Checkers, Spades and Whist.
// Made by build-site.py from online/server.js and the rules in index.html (Classic), remi/rules.js (Remi), cruce/rules.js (Cruce), dominoes/rules.js (Dominoes), backgammon/rules.js (Backgammon), hearts/rules.js (Hearts), cribbage/rules.js (Cribbage), septica/rules.js (Șeptică), checkers/rules.js (Checkers), spades/rules.js (Spades) and whist/rules.js (Whist). Edit those, not the built copy.
import {DurableObject} from 'cloudflare:workers';

const WAIT=25000;           // quick match: the longest anyone waits for other players (4 seconds in the tests)
const GONE=20e3;            // without a connection for this long: the computer plays until the player is back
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
const LOOK=8000; // a player's clock starts this much later, so there is time to look at the table first
function startTurn(st){
  const p=st.players[st.cur];st.turnId=(st.turnId||0)+1;st.turnStart=Date.now()+(p.bot||p.away?0:LOOK);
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

/* ---------- Tessera Remi has its own rules, kept apart from the Classic ones above ---------- */
const REMI=(()=>{
/* ---------- tiles ---------- */
const TILES=[];
for(let d=0;d<2;d++)for(let c=0;c<4;c++)for(let n=1;n<=13;n++)TILES.push({n,c});
TILES.push({n:0,c:-1},{n:0,c:-1});
const T=i=>TILES[i],isJ=i=>TILES[i].n===0,kind=i=>T(i).c*13+T(i).n-1;
const sum=a=>a.reduce((x,y)=>x+y,0);
const clone=o=>JSON.parse(JSON.stringify(o));
let shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a};
const FIRST=45,OUT=50,NEVER=100,BONUS=50;
// points in the final count, for tiles laid down and for tiles left over
const worth=i=>isJ(i)?50:T(i).n===1?25:T(i).n<10?5:10;
// points toward the first play: p is the place in a run, 1 to 14 (14 = a 1 after the 13)
const runWorth=p=>p<10?5:10,groupWorth=n=>n===1?25:n<10?5:10;

/* ---------- sets ---------- */
// what a set means in exactly this order; a star stands for the tile its place calls for
function read(s){
  const no={ok:false,value:0},n=s.length,js=s.filter(isJ).length,real=s.filter(i=>!isJ(i));
  if(n<3||n>13||js*2>real.length)return no;
  const num=T(real[0]).n;
  if(n<=4&&real.every(i=>T(i).n===num)&&new Set(real.map(i=>T(i).c)).size===real.length)return{ok:true,type:'group',value:n*groupWorth(num),num};
  const c=T(real[0]).c,at=s.findIndex(i=>!isJ(i)&&T(i).n!==1);if(at<0)return no;
  const from=T(s[at]).n-at;if(from<1||from+n-1>14)return no;
  if(!s.every((i,k)=>isJ(i)||(T(i).c===c&&T(i).n===(from+k===14?1:from+k))))return no;
  return{ok:true,type:'run',value:sum(s.map((_,k)=>runWorth(from+k))),c,from,to:from+n-1};
}
// puts loose tiles in the best order; the result may still be no valid set
function arrange(ids){
  const js=ids.filter(isJ),real=ids.filter(i=>!isJ(i)).sort((a,b)=>T(a).n-T(b).n||T(a).c-T(b).c);
  const group=[...real,...js];if(read(group).ok)return group;
  let best=null,top=0;
  for(const high of[0,1]){
    const p=i=>high&&T(i).n===1?14:T(i).n,r=[...real].sort((a,b)=>p(a)-p(b)),n=ids.length;if(!r.length)break;
    const from=Math.max(1,Math.min(p(r[0]),15-n)),q=[...js],o=[];
    for(let k=from;k<from+n;k++){const i=r.find(i=>p(i)===k&&!o.includes(i));o.push(i!=null?i:q.shift())}
    if(o.includes(undefined))continue;
    const a=read(o);if(a.ok&&a.value>top){best=o;top=a.value}
  }
  return best||group;
}
// adds one tile to a set lying on the table, which is never rearranged.
// Returns the new set, and the star if the tile took its place; null if the tile does not fit
function addTo(s,id,left){
  const a=read(s);if(!a.ok)return null;
  const yes=(x,out)=>read(x).ok?{set:x,out}:null;
  if(a.type==='group'){
    if(isJ(id))return s.length<4?yes([...s,id]):null;
    if(T(id).n!==a.num||s.some(i=>!isJ(i)&&T(i).c===T(id).c))return null;
    if(s.length<4)return yes([...s.filter(i=>!isJ(i)),id,...s.filter(isJ)]);
    const k=s.findIndex(isJ);return k<0?null:yes(s.map((x,i)=>i===k?id:x),s[k]);
  }
  if(isJ(id)){const L=a.from>1&&yes([id,...s]),R=a.to<14&&yes([...s,id]);return(left?L||R:R||L)||null}
  if(T(id).c!==a.c)return null;
  const is=p=>T(id).n===(p===14?1:p);
  const k=s.findIndex((x,i)=>isJ(x)&&is(a.from+i));if(k>=0)return yes(s.map((x,i)=>i===k?id:x),s[k]);
  if(a.to<14&&is(a.to+1)){const x=yes([...s,id]);if(x)return x}
  return a.from>1&&is(a.from-1)?yes([id,...s]):null;
}

/* ---------- a turn: take a tile, lay down if you like, discard one ---------- */
const NAMES=['Mira','Otto','Juno'];
function deal(st){
  const pool=shuffle(TILES.map((_,i)=>i)),n=st.players.length;
  st.round=(st.round||0)+1;st.cur=(st.round-1)%n;
  st.players.forEach((p,i)=>{p.rack=pool.splice(0,i===st.cur?15:14);p.melded=false;p.laid=0;p.strikes=0;p.away=false;p.awayCount=0;p.bonus=false});
  st.up=st.atu?pool.pop():null;
  if(st.up!=null)st.players.forEach(p=>p.bonus=p.rack.some(i=>isJ(st.up)?isJ(i):!isJ(i)&&kind(i)===kind(st.up)));
  st.pool=pool;st.row=[];st.table=[];st.over=null;st.log=[];st.recent=[];st.last=null;st.lobby=false;
  begin(st,'play'); // the first player has 15 tiles and starts by discarding
}
const LOOK=8000; // a player's clock starts this much later, so there is time to look at the table first
function begin(st,phase){
  const p=st.players[st.cur];st.turnId=(st.turnId||0)+1;st.turnStart=Date.now()+(p.bot||p.away?0:LOOK);st.phase=phase;st.take=null;st.drew=false;mark(st);
}
function mark(st){st.start={table:clone(st.table),rack:[...st.players[st.cur].rack],row:[...st.row],phase:st.phase}}
function back(st){const s=clone(st.start);st.table=s.table;st.players[st.cur].rack=s.rack;st.row=s.row;st.phase=s.phase;st.take=null}
function drawTile(st){const t=st.pool.pop();st.players[st.cur].rack.push(t);st.phase='play';st.drew=true;mark(st);return t}
const base=st=>st.start.table.length; // sets from here on were started this turn
// may the player take this tile of the discard row (and all after it)? Returns the reason if not
function noTake(st,k){
  const p=st.players[st.cur],x=st.row[k];
  if(st.phase!=='draw')return'You already have your tile for this turn.';
  if(!p.melded)return`You can take from the discard row after your first play of ${FIRST} points. Draw a tile instead.`;
  if(p.rack.length<3)return'With one or two tiles left you have to draw.';
  if(st.table.some(s=>addTo(s,x)))return null;
  for(let a=0;a<p.rack.length;a++)for(let b=a+1;b<p.rack.length;b++)if(read(arrange([x,p.rack[a],p.rack[b]])).ok)return null;
  return'You can only take a tile that you can play right away.';
}
function takeTile(st,k){st.take=st.row[k];st.players[st.cur].rack.push(...st.row.splice(k));st.phase='play'}
const firstPlay=st=>{const a=st.table.slice(base(st)).map(read).filter(a=>a.ok);return{value:sum(a.map(a=>a.value)),run:a.some(a=>a.type==='run'),sets:st.table.length-base(st)}};
// why this turn cannot end yet; null if all is well
function problem(st){
  const on=new Set(st.table.flat()),p=st.players[st.cur];
  if(st.phase!=='play')return'Draw a tile first.';
  if(st.table.some(s=>!read(s).ok))return'A set outlined in red is not complete. Add to it, take it back, or press Undo.';
  if(st.start.table.flat().some(i=>!on.has(i)))return'Play the star you took from the table before you discard, or press Undo.';
  if(st.take!=null&&!on.has(st.take))return`Play the ${tileName(st.take)} you took before you discard, or press Undo.`;
  if(!p.melded){const f=firstPlay(st);
    if(f.sets&&f.value<FIRST)return`Your first play needs at least ${FIRST} points. You have ${f.value}. Add more, or press Undo.`;
    if(f.sets&&!f.run)return'Your first play needs at least one run, such as 5 6 7 in one color. Add one, or press Undo.'}
  if(!p.rack.length)return'You need one tile left to discard. Press Undo and keep one.';
  return null;
}
const tileName=i=>isJ(i)?'star':['red','blue','amber','teal'][T(i).c]+' '+T(i).n;
function discard(st,id,how){
  const i=st.cur,p=st.players[i],was=new Set(st.start.table.flat()),mine=st.table.flat().filter(x=>!was.has(x)),all=!p.melded;
  p.laid+=sum(mine.map(worth)); // a star that only moved stays with the player who laid it down first
  if(st.table.length>base(st))p.melded=true;
  p.rack.splice(p.rack.indexOf(id),1);st.row.push(id);
  const e={i,n:mine.length,d:id,took:st.take!=null?st.start.row.length-st.start.row.indexOf(st.take):0,how:how||''};
  const k=Math.max(1,st.players.length-1);
  st.log=[...st.log,e].slice(-k);st.recent=[...st.recent,mine].slice(-k);st.last={...e,turnId:st.turnId};
  if(!p.rack.length)return finishRound(st,i,all);
  if(!st.pool.length)return finishRound(st,null,false);
  st.cur=(i+1)%st.players.length;begin(st,'draw');
}
function finishRound(st,w,all){
  const rows=st.players.map((p,i)=>{
    const left=sum(p.rack.map(worth)),out=i===w?OUT*(all?2:1):0,bonus=p.bonus?BONUS:0;
    return{laid:p.laid,left,out,bonus,never:!p.melded,total:(p.melded?p.laid-left:-NEVER)+out+bonus};
  });
  const out=w!=null;if(!out)w=rows.reduce((b,r,i)=>r.total>rows[b].total?i:b,0);
  st.players.forEach((p,i)=>p.score+=rows[i].total);
  st.over={w,out,all:out&&all,rows,id:Math.random().toString(36).slice(2,10)};st.turnId++;
}
// time is up: everything goes back, and a tile is drawn and discarded for the player
function timeUp(st){
  const p=st.players[st.cur];back(st);if(st.phase==='draw')drawTile(st);
  p.strikes=(p.strikes||0)+1;if(p.strikes>=2&&!p.away){p.away=true;p.awayCount++}
  discard(st,worst(st,p.rack),'time');
}

/* ---------- the computer player ---------- */
const CANDS=[],BY=Array.from({length:52},()=>[]);
{
  const add=(k,j,value,run)=>{const c={k,j,value,run,w:sum(k.map(x=>(x%13===0?25:x%13<9?5:10)+4))+j*54};CANDS.push(c);k.forEach(x=>BY[x].push(c))};
  for(let c=0;c<4;c++)for(let len=3;len<=5;len++)for(let s=1;s+len-1<=14;s++){
    const ps=[...Array(len)].map((_,i)=>s+i),v=sum(ps.map(runWorth)),kd=p=>c*13+(p===14?0:p-1);
    add(ps.map(kd),0,v,true);
    ps.forEach((p,i)=>{if(len===3||(i&&i<len-1))add(ps.filter(q=>q!==p).map(kd),1,v,true)});
  }
  for(let n=1;n<=13;n++)for(let m=1;m<16;m++){
    const k=[0,1,2,3].filter(c=>m>>c&1).map(c=>c*13+n-1);
    if(k.length>=3)add(k,0,k.length*groupWorth(n),false);
    if(k.length===2||k.length===3)add(k,1,(k.length+1)*groupWorth(n),false);
  }
}
// best sets from loose tiles; need = a tile that has to be in one of them
function solve(ids,melded,limit,need){
  const cnt=new Int8Array(52),js=ids.filter(isJ),nk=need!=null&&!isJ(need)?kind(need):-1;let jk=js.length,nodes=0,best=0,sets=null,rest=jk*54;
  for(const i of ids)if(!isJ(i)){cnt[kind(i)]++;rest+=worth(i)+4}
  const cur=[];
  const ok=()=>(need==null||(nk>=0?cur.some(c=>c.k.includes(nk)):cur.some(c=>c.j)))&&(melded||(sum(cur.map(c=>c.value))>=FIRST&&cur.some(c=>c.run)));
  const go=(k,got,rest)=>{
    if(got>best&&ok()){best=got;sets=[...cur]}
    if(++nodes>limit||got+rest<=best)return;
    while(k<52&&!cnt[k])k++;
    if(k===52)return;
    for(const c of BY[k]){
      if(c.j>jk||!c.k.every(x=>cnt[x]))continue;
      c.k.forEach(x=>cnt[x]--);jk-=c.j;cur.push(c);go(k,got+c.w,rest-c.w);cur.pop();jk+=c.j;c.k.forEach(x=>cnt[x]++);
    }
    cnt[k]--;go(k,got,rest-(k%13===0?25:k%13<9?5:10)-4);cnt[k]++;
  };
  go(0,0,rest);if(!sets)return[];
  const pool=need!=null?[need,...ids.filter(i=>i!==need)]:[...ids];
  return sets.map(c=>{const s=c.k.map(x=>pool.splice(pool.findIndex(i=>!isJ(i)&&kind(i)===x),1)[0]);for(let j=0;j<c.j;j++)s.push(pool.splice(pool.findIndex(isJ),1)[0]);return arrange(s)});
}
// everything worth laying down now. Sets already on the table keep their places in the list
function plan(rack,table,melded,diff,need){
  const go=(hand,first)=>{
    let t=table.map(s=>[...s]),r=[...hand];let adds=[];const b=t.length,take=i=>r.splice(r.indexOf(i),1);
    const lay=(i,from)=>{
      for(let k=from;k<t.length;k++){
        const a=addTo(t[k],i);if(!a)continue;
        if(a.out!=null){ // the star has to find a new place at once
          if(diff==='easy')continue;
          const r2=r.filter(x=>x!==i),t2=t.map((s,q)=>q===k?a.set:s);let done=false;const ad=k<b?[{s:k,i}]:[];
          for(let x=0;x<r2.length&&!done;x++)for(let y=x+1;y<r2.length&&!done;y++){const s=arrange([r2[x],r2[y],a.out]);if(read(s).ok){t2.push(s);r2.splice(y,1);r2.splice(x,1);done=true}}
          for(let q=from;q<t2.length&&!done;q++){const z=addTo(t2[q],a.out);if(z&&z.out==null){t2[q]=z.set;done=true;if(q<b)ad.push({s:q,i:a.out})}}
          if(!done)continue;t=t2;r=r2;adds.push(...ad);return true;
        }
        t[k]=a.set;take(i);if(k<b)adds.push({s:k,i});return true;
      }
      return false;
    };
    if(first&&!lay(need,0))return null;
    for(const s of solve(r,melded,{easy:400,normal:4000,hard:20000}[diff]||4000,first?null:need)){t.push(s);s.forEach(take)}
    if(need!=null&&r.includes(need))return null;
    if(melded||t.length>b)for(let ch=true;ch;){ch=false;for(const i of[...r].sort((x,y)=>isJ(x)-isJ(y)))if(r.includes(i)&&lay(i,melded?0:b)){ch=true}}
    return{table:t,rack:r,adds,n:hand.length-r.length,pts:sum(hand.map(worth))-sum(r.map(worth))};
  };
  const good=p=>p?p.pts-.6*sum(p.rack.map(worth)):-1e9,best=hand=>{
    const a=need!=null&&melded?go(hand,true):null,b=go(hand,false);return good(a)>good(b)?a:b};
  let p=best(rack);
  if(p&&!p.rack.length){ // one tile has to stay for the discard
    p=null;const seen=new Set();
    for(const d of rack){if(d===need||seen.has(isJ(d)?-1:kind(d)))continue;seen.add(isJ(d)?-1:kind(d));
      const q=best(rack.filter(i=>i!==d));if(!q)continue;q.rack.push(d);if(!p||q.rack.length<p.rack.length||(q.rack.length===p.rack.length&&q.pts>p.pts))p=q}
  }
  return p&&(need==null||!p.rack.includes(need))?p:null;
}
// the least useful tile of a rack
function worst(st,rack,careless=0){
  const row=st.row.map(i=>isJ(i)?-1:kind(i)),late=st.players.some((p,i)=>i!==st.cur&&(p.melded||p.rack.length<8));
  const use=i=>{
    if(isJ(i))return 999;
    const{n,c}=T(i);let u=0;const gone=k=>row.filter(x=>x===k).length+st.table.flat().filter(x=>!isJ(x)&&kind(x)===k).length;
    if(rack.some(x=>x!==i&&!isJ(x)&&kind(x)===kind(i)))u-=4;
    const cs=new Set();
    for(const x of rack){if(x===i||isJ(x))continue;const t=T(x);
      if(t.n===n&&t.c!==c&&!cs.has(t.c)){cs.add(t.c);u+=5-[0,1,2,3].filter(q=>q!==c&&q!==t.c).reduce((s,q)=>s+gone(q*13+n-1),0)}
      if(t.c===c){const d=Math.min(Math.abs(t.n-n),n===1?14-t.n:99,t.n===1?14-n:99);if(d===1)u+=6;else if(d===2)u+=4}}
    if(late)u-=worth(i)/6;
    if(late&&st.table.some(s=>addTo(s,i)))u+=5; // would help the others
    return u;
  };
  const r=[...rack].sort((a,b)=>use(a)-use(b)||worth(b)-worth(a));
  return r[careless&&r.length>4?Math.random()*careless|0:0];
}
// the best tile to take from the discard row, or -1 to draw
function bestTake(st,diff){
  const p=st.players[st.cur];if(!p.melded||diff==='easy')return-1;
  const val=q=>q?q.pts-1.5*sum(q.rack.map(worth))+(q.rack.length===1?60:0):-1e9;
  let top=val(plan(p.rack,st.table,true,diff))+4,at=-1;
  for(let k=st.row.length-1;k>=Math.max(0,st.row.length-(diff==='hard'?16:2));k--){
    if(noTake(st,k))continue;
    const v=val(plan([...p.rack,...st.row.slice(k)],st.table,true,'normal',st.row[k]));if(v>top){top=v;at=k}
  }
  return at;
}
function botTurn(st){
  const p=st.players[st.cur],d=st.diff;
  if(st.phase==='draw'){const k=bestTake(st,d);k>=0?takeTile(st,k):drawTile(st)}
  let q=plan(p.rack,st.table,p.melded,d,st.take);
  if(!q&&st.take!=null){back(st);drawTile(st);q=plan(p.rack,st.table,p.melded,d)}
  if(q){st.table=q.table;p.rack=q.rack}
  discard(st,worst(st,p.rack,{easy:5,normal:2}[d]),p.away?'bot':'');
}

return{use:f=>{shuffle=f},NAMES,deal,botTurn,drawTile,takeTile,noTake,discard,problem,timeUp,back,base,addTo,arrange,read,clone,isJ};
})();
/* ---------- Cruce, the card game ---------- */
const CRUCE=(()=>{
/* Cruce: rules and computer players. A card is a number 0-23: suit = c/6|0, rank = c%6.
   Suits: 0 red, 1 bells, 2 leaves, 3 acorns. Ranks, low to high: nine, two, three, four, ten, ace. */
const PTS=[0,2,3,4,10,11],suit=c=>c/6|0,rank=c=>c%6,team=p=>p%2;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const sortHand=h=>h.sort((a,b)=>suit(a)-suit(b)||b-a);

function newGame(o){return deal({n:o.n||4,target:o.target||11,beat:!!o.beat,score:[0,0],dealer:(Math.random()*(o.n||4))|0,hand:0})}
// 4 players: 6 cards each. 2 players: 8 each and 8 in the stock.
function deal(S){
  const d=shuffleDeck([...Array(24).keys()]),k=S.n===4?6:8;
  S.hands=Array.from({length:S.n},()=>sortHand(d.splice(0,k)));S.stock=d;S.hand++;
  Object.assign(S,{phase:'bid',turn:(S.dealer+1)%S.n,bids:Array(S.n).fill(null),high:0,bidder:-1,trump:null,trick:[],won:-1,pts:[0,0],ann:[0,0],tricks:[0,0],seen:[],voids:Array.from({length:S.n},()=>[0,0,0,0]),known:{},last:null,result:null});
  return S;
}
// everybody speaks once; a bid must be higher than the one before. b = 0 is a pass
function bid(S,b){
  if(S.phase!=='bid'||b&&(b<=S.high||b>6))return false;
  S.bids[S.turn]=b;if(b){S.high=b;S.bidder=S.turn}
  if(S.turn===S.dealer){if(S.high){S.phase='play';S.turn=S.bidder}else S.phase='passed'}
  else S.turn=(S.turn+1)%S.n;
  return true;
}
const nextHand=S=>{S.dealer=(S.dealer+1)%S.n;return deal(S)};
const above=(c,b,tr)=>suit(c)===suit(b)?c>b:suit(c)===tr; // does c beat b, the best card so far
function best(S){let b=S.trick[0];for(const x of S.trick)if(above(x.c,b.c,S.trump))b=x;return b}
function legal(S,p){
  const h=S.hands[p];if(!S.trick.length||S.stock.length)return h; // while there is a stock (2 players) any card may be played
  const l=suit(S.trick[0].c),same=h.filter(c=>suit(c)===l);
  if(same.length){
    const b=best(S).c;if(S.beat&&suit(b)===l){const up=same.filter(c=>c>b);if(up.length)return up}
    return same;
  }
  const tr=h.filter(c=>suit(c)===S.trump);return tr.length?tr:h;
}
// the three and four of one suit, shown when one of them is led
const pairOf=c=>rank(c)===2?c+1:rank(c)===3?c-1:-1;
function announce(S,p,c){if(S.trick.length)return 0;const m=pairOf(c);return m>=0&&S.hands[p].includes(m)?(S.trump===null||suit(c)===S.trump?40:20):0}
function play(S,c){
  const p=S.turn,h=S.hands[p],i=h.indexOf(c);
  if(S.phase!=='play'||S.won>=0||i<0||!legal(S,p).includes(c))return false;
  const a=announce(S,p,c);if(S.trump===null)S.trump=suit(c);
  if(a){S.ann[team(p)]+=a;S.known[pairOf(c)]=p}
  if(S.trick.length&&!S.stock.length&&suit(c)!==suit(S.trick[0].c)){S.voids[p][suit(S.trick[0].c)]=1;if(suit(c)!==S.trump)S.voids[p][S.trump]=1}
  h.splice(i,1);S.trick.push({p,c,a});S.seen.push(c);
  if(S.trick.length===S.n)S.won=best(S).p;else S.turn=(p+1)%S.n;
  return true;
}
// the winner takes the trick, draws first if there is a stock, and leads
function collect(S){
  const w=S.won;if(w<0)return;
  for(const x of S.trick)S.pts[team(w)]+=PTS[rank(x.c)];
  S.tricks[team(w)]++;S.last=S.trick;S.trick=[];S.won=-1;S.turn=w;
  if(S.stock.length)for(let k=0;k<S.n;k++){const h=S.hands[(w+k)%S.n];h.push(S.stock.pop());sortHand(h)}
  if(!S.hands[w].length)finish(S);
}
// every full 33 is worth one point; the bidding side loses its bid if it falls short
function points(S){
  const tot=[0,1].map(t=>S.pts[t]+S.ann[t]),b=team(S.bidder);
  return tot.map((x,t)=>{const g=x/33|0;return t===b&&g<S.high?-S.high:g});
}
function finish(S){
  const got=points(S);S.phase='over';got.forEach((g,t)=>S.score[t]+=g);
  const[a,b]=S.score;S.result={got,win:Math.max(a,b)>=S.target&&a!==b?(a>b?0:1):-1};
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
// a quick sensible card, used to play imagined hands to the end
function quick(S){
  const p=S.turn,h=S.hands[p];
  if(!S.trick.length){
    if(S.trump===null){
      let b=h[0],v=-1;
      for(let s=0;s<4;s++){const q=h.filter(c=>suit(c)===s);if(!q.length)continue;
        const m=q.includes(s*6+2)&&q.includes(s*6+3),x=q.length*3+(m?9:0)+(q.includes(s*6+5)?2:0);if(x>v){v=x;b=m?s*6+3:Math.max(...q)}}
      return b;
    }
    let m=-1;for(const c of h)if(rank(c)===3&&h.includes(c-1)&&(m<0||suit(c)===S.trump))m=c;
    if(m>=0)return m;
    let top=-1,low=h[0],lv=99;
    for(const c of h){
      const up=suit(c)*6+5;let boss=true;for(let x=c+1;x<=up;x++)if(!S.seen.includes(x)&&!h.includes(x)){boss=false;break}
      if(boss&&(top<0||suit(top)!==S.trump&&(suit(c)===S.trump||c%6>top%6)))top=c;
      const v=PTS[rank(c)]+(suit(c)===S.trump?5:0)+(pairOf(c)>=0&&!S.seen.includes(pairOf(c))?2:0);if(v<lv){lv=v;low=c}
    }
    return top>=0?top:low;
  }
  const L=legal(S,p);if(L.length===1)return L[0];
  const b=best(S),mine=team(b.p)===team(p),end=S.trick.length===S.n-1;
  const cost=c=>PTS[rank(c)]+(suit(c)===S.trump?6:0);
  let w=-1,lo=L[0],hi=L[0];
  for(const c of L){
    if(cost(c)<cost(lo))lo=c;
    if(suit(c)!==S.trump||suit(hi)===S.trump)if(suit(hi)===S.trump&&suit(c)!==S.trump||PTS[rank(c)]>PTS[rank(hi)])hi=c;
    if(above(c,b.c,S.trump)){if(w<0)w=c;else if(suit(c)!==S.trump&&suit(w)===S.trump)w=c;else if((suit(c)===S.trump)===(suit(w)===S.trump)&&(end&&suit(c)!==S.trump?c>w:end?c<w:c>w))w=c}
  }
  if(mine&&(end||rank(b.c)===5||suit(b.c)===S.trump))return hi;
  if(S.stock.length){ // nothing has to be followed yet: only take what is worth it
    const v=PTS[rank(b.c)];return w>=0&&(suit(w)!==S.trump||v>=10)?w:lo;
  }
  return w>=0&&!mine?w:lo;
}
// deal the cards p cannot see at random, respecting what the others have shown
function imagine(S,p){
  const un=[];for(let c=0;c<24;c++)if(!S.seen.includes(c)&&!S.hands[p].includes(c))un.push(c);
  const need=S.hands.map((h,i)=>i===p?0:h.length);
  const T={n:S.n,beat:S.beat,phase:'play',turn:S.turn,trump:S.trump,won:-1,bidder:S.bidder,high:S.high,score:[0,0],target:99,known:{},voids:S.voids.map(v=>[...v]),
    pts:[...S.pts],ann:[...S.ann],tricks:[0,0],trick:[...S.trick],seen:[...S.seen]};
  for(let go=0;;go++){
    const h=S.hands.map((x,i)=>i===p?[...x]:[]),left=mix([...un]),st=[];let ok=true;
    // cards with the fewest possible owners first
    const can=c=>{const o=[];for(let i=0;i<S.n;i++)if(i!==p&&(go>20||!S.voids[i][suit(c)]))o.push(i);return o};
    left.sort((a,b)=>(S.known[a]!=null?0:can(a).length)-(S.known[b]!=null?0:can(b).length));
    for(const c of left){
      if(S.known[c]!=null&&S.known[c]!==p){h[S.known[c]].push(c);continue}
      const o=can(c).map(i=>[i,need[i]-h[i].length-Object.entries(S.known).filter(([k,q])=>q===i&&un.includes(+k)&&!h[i].includes(+k)).length]).filter(x=>x[1]>0);
      const free=S.stock.length-st.length,sum=o.reduce((a,x)=>a+x[1],0)+free;
      if(sum<=0){ok=false;break}
      let r=Math.random()*sum,to=-1;for(const[i,k]of o){if((r-=k)<0){to=i;break}}
      if(to<0)st.push(c);else h[to].push(c);
    }
    if(ok||go>40){if(!ok)continue;T.hands=h;T.stock=mix(st);return T}
  }
}
function playOut(T){while(T.phase==='play'){if(T.won>=0)collect(T);else play(T,quick(T))}return T}
function worth(T,t){const g=points(T);return g[t]-g[1-t]+(T.pts[t]+T.ann[t]-T.pts[1-t]-T.ann[1-t])/160}
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),stock:[...T.stock],trick:[...T.trick],seen:[...T.seen],pts:[...T.pts],ann:[...T.ann],tricks:[0,0],score:[0,0],known:{},voids:T.voids.map(v=>[...v])});
const LEVEL={easy:{deals:0,slip:.2},normal:{deals:8,slip:0},hard:{deals:60,slip:0}};
function chooseCard(S,level){
  const L=legal(S,S.turn),lv=LEVEL[level],p=S.turn;if(L.length===1)return L[0];
  if(!lv.deals){if(Math.random()<lv.slip)return L[Math.random()*L.length|0];return quick({...S,phase:'play'})}
  const sum=L.map(()=>0);
  for(let k=0;k<lv.deals;k++){const T=imagine(S,p);L.forEach((c,i)=>{const U=copy(T);play(U,c);sum[i]+=worth(playOut(U),team(p))})}
  return L[sum.indexOf(Math.max(...sum))];
}
// try out what the hand is worth as the one who names trumps, and what it is worth to pass
function chooseBid(S,level){
  const p=S.turn,me=team(p),deals=level==='hard'?60:level==='normal'?24:12,h=S.hands[p];
  // one opening card for each suit
  const open=[];for(let s=0;s<4;s++){const q=h.filter(c=>suit(c)===s);if(q.length)open.push(q.includes(s*6+2)&&q.includes(s*6+3)?s*6+3:Math.max(...q))}
  const res=open.map(()=>[]);let pass=0;
  const base={...S,phase:'play',bidder:p,high:1};
  for(let k=0;k<deals;k++){
    const T=imagine(base,p);
    open.forEach((c,i)=>{const U=copy(T);U.turn=p;play(U,c);playOut(U);res[i].push([U.pts[me]+U.ann[me],U.pts[1-me]+U.ann[1-me]])});
    const others=[];for(let i=0;i<S.n;i++)if(i!==p)others.push(i);
    const q=S.bidder>=0?S.bidder:others[Math.random()*others.length|0],U=copy(T);
    U.turn=q;U.bidder=q;U.high=S.high||1;playOut(U);pass+=worth(U,me);
  }
  pass/=deals;if(S.bidder<0&&p===S.dealer)pass=0; // everybody else passed: the cards are dealt again
  const care=level==='easy'?-.5+Math.random()*1.2:.15;let b=0,top=pass+care;
  for(let x=S.high+1;x<=5;x++)for(const r of res){
    const v=r.reduce((a,[m,o])=>a+((m/33|0)>=x?(m/33|0):-x)-(o/33|0)+(m-o)/160,0)/deals+(p===S.dealer?0:.12*x);
    if(v>top){top=v;b=x}
  }
  return b;
}
return{use:f=>{shuffleDeck=f},NAMES:['Ana','Radu','Ilinca','Mihai'],newGame,nextHand,bid,play,collect,chooseBid,chooseCard};
})();
/* ---------- Dominoes ---------- */
const DOMI=(()=>{
/* Dominoes with a double-six set: rules, computer player and the layout of the line on the table.
   A tile is a number 0-27, TILE[t] = [low half, high half]. The line runs from its left end to its right end;
   every piece in it is {t,l,r}: the tile, its half toward the left end and its half toward the right end. */
const TILE=[];for(let a=0;a<7;a++)for(let b=a;b<7;b++)TILE.push([a,b]);
const pips=t=>TILE[t][0]+TILE[t][1],isDouble=t=>TILE[t][0]===TILE[t][1],count=h=>h.reduce((s,t)=>s+pips(t),0),has=(t,v)=>TILE[t][0]===v||TILE[t][1]===v;
const mixTiles=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleTiles=mixTiles; // the game server puts a stronger shuffle here
const sortTiles=h=>h.sort((a,b)=>a-b);

// mode 'draw': who cannot play draws. mode 'block': who cannot play passes
function newGame(o){return deal({n:2,mode:o.mode==='block'?'block':'draw',target:o.target||100,score:[0,0],hand:0,next:-1})}
function deal(S){
  const d=shuffleTiles([...TILE.keys()]);
  S.hands=[sortTiles(d.splice(0,7)),sortTiles(d.splice(0,7))];S.stock=d;S.hand++;
  // the first round is opened by the highest double, or by the heaviest tile when nobody has a double; later the last winner opens
  const best=h=>Math.max(...h.map(t=>(isDouble(t)?100:0)+pips(t)+TILE[t][1]/10));
  Object.assign(S,{phase:'play',turn:S.next>=0?S.next:best(S.hands[0])>best(S.hands[1])?0:1,won:-1,line:[],left:0,moves:0,passes:0,voids:[[],[]],last:null,result:null});
  S.opened=S.turn;return S;
}
const nextHand=deal;
const ends=S=>S.line.length?[S.line[0].l,S.line[S.line.length-1].r]:null;
// where a tile can go: 0 = left end, 1 = right end. The first tile has one place
function places(S,t){const e=ends(S);return!e?[1]:[0,1].filter(i=>has(t,e[i]))}
const canPlay=(S,p=S.turn)=>S.hands[p].some(t=>places(S,t).length);
const canDraw=S=>S.phase==='play'&&S.mode==='draw'&&S.stock.length>0&&!canPlay(S);
const canPass=S=>S.phase==='play'&&!canPlay(S)&&!canDraw(S);
function lay(S,t,end){
  const e=ends(S),[a,b]=TILE[t];
  if(!e)S.line.push({t,l:a,r:b});
  else if(end)S.line.push({t,l:e[1],r:a===e[1]?b:a});
  else{S.line.unshift({t,l:a===e[0]?b:a,r:e[0]});S.left++}
}
function play(S,t,end){
  const p=S.turn,h=S.hands[p],i=h.indexOf(t);
  if(S.phase!=='play'||i<0||!places(S,t).includes(end))return false;
  h.splice(i,1);lay(S,t,end);S.passes=0;S.moves++;S.last={p,k:'tile',t,end};
  if(!h.length)finish(S,p,false);else S.turn=1-p;
  return true;
}
const noteVoid=(S,p)=>{const e=ends(S);if(e)S.voids[p]=[...new Set([...S.voids[p],...e])]};
// draws until a tile fits. The turn goes on, unless the pile runs out first: then it is a pass
function draw(S){
  if(!canDraw(S))return false;
  const p=S.turn;let n=0,fits=false;
  while(S.stock.length&&!fits){const t=S.stock.pop();S.hands[p].push(t);n++;fits=places(S,t).length>0}
  // the others know what was missing before, and that the last tile drawn fits
  noteVoid(S,p);if(fits)S.voids[p]=[];
  sortTiles(S.hands[p]);S.moves++;S.last={p,k:'draw',n,out:!fits};
  if(fits)S.passes=0;else gone(S,p);
  return true;
}
function pass(S){
  if(!canPass(S))return false;
  const p=S.turn;noteVoid(S,p);S.moves++;S.last={p,k:'pass'};gone(S,p);return true;
}
function gone(S,p){S.passes++;if(S.passes>1)finish(S,-1,true);else S.turn=1-p}
// the winner gets the pips left in the other hand. On a blocked table the lower hand wins; with equal hands nobody scores
function finish(S,w,blocked){
  const left=S.hands.map(count);if(blocked)w=left[0]===left[1]?-1:left[0]<left[1]?0:1;
  const got=[0,0];if(w>=0)got[w]=left[1-w];
  S.phase='over';got.forEach((g,i)=>S.score[i]+=g);S.next=w>=0?w:1-S.opened;
  S.result={by:w,got,left,blocked,shown:S.hands.map(h=>[...h]),win:w>=0&&S.score[w]>=S.target?w:-1};
}

/* ---------- computer player: it only uses what a person at the table could know ---------- */
const movesOf=S=>S.hands[S.turn].flatMap(t=>{const q=places(S,t),e=ends(S);return(q.length===2&&e[0]===e[1]&&isDouble(t)?[0]:q).map(end=>({t,end}))});
function after(S,m){const e=ends(S),[a,b]=TILE[m.t];if(!e)return[a,b];const v=e[m.end],x=a===v?b:a;return m.end?[e[0],x]:[x,e[1]]}
// counts pips, gets rid of doubles early, keeps different numbers, and closes ends the other player could not follow
function worth(S,m,skill){
  const p=S.turn,rest=S.hands[p].filter(t=>t!==m.t),e=after(S,m);
  let v=pips(m.t)*.55+(isDouble(m.t)?2.2+pips(m.t)*.12:0);
  if(!rest.length)return 1e3;
  const own=rest.filter(t=>has(t,e[0])||has(t,e[1])).length;v+=Math.min(own,4)*1.1;if(!own)v-=3.5;
  v+=new Set(rest.flatMap(t=>TILE[t])).size*.35;
  if(skill){
    const miss=S.voids[1-p];v+=(miss.includes(e[0])?3:0)+(miss.includes(e[1])?3:0);
    const out=x=>S.line.filter(q=>has(q.t,x)).length+rest.filter(t=>has(t,x)).length+(has(m.t,x)?1:0);v+=((out(e[0])-3)+(out(e[1])-3))*.45;
  }
  return v;
}
const pickBest=(L,f)=>{let b=L[0],v=-1e9;for(const m of L){const x=f(m);if(x>v){v=x;b=m}}return b};
const copyS=S=>({...S,hands:S.hands.map(h=>[...h]),stock:[...S.stock],line:S.line.map(x=>({...x})),voids:S.voids.map(v=>[...v]),score:[0,0]});
function step(S,f){if(canPlay(S)){const m=f(S);play(S,m.t,m.end)}else draw(S)||pass(S)}
// a hidden hand that fits everything seen so far; gives up on the known gaps when that is impossible
function imagine(S){
  const me=S.turn,U=copyS(S),seen=new Set([...S.hands[me],...S.line.map(x=>x.t)]),rest=mixTiles([...TILE.keys()].filter(t=>!seen.has(t))),k=S.hands[1-me].length,no=S.voids[1-me];
  const ok=rest.filter(t=>!no.some(v=>has(t,v))),bad=rest.filter(t=>no.some(v=>has(t,v)));
  const pool=[...ok,...bad];U.hands[1-me]=pool.slice(0,k);U.stock=mixTiles(pool.slice(k));return U;
}
function choose(S,level){
  const L=movesOf(S);if(!L.length)return null;if(L.length===1)return L[0];
  if(level==='easy')return Math.random()<.55?L[Math.random()*L.length|0]:pickBest(L,m=>pips(m.t));
  if(level!=='hard'||!S.line.length)return pickBest(L,m=>worth(S,m,level==='hard')+Math.random()*(level==='hard'?.2:1.2));
  const me=S.turn,sum=L.map(m=>worth(S,m,true)*.25),quick=U=>pickBest(movesOf(U),m=>worth(U,m,false)+Math.random()*1.5);
  for(let n=0;n<48;n++){
    const W=imagine(S);
    L.forEach((m,i)=>{const U=copyS(W);play(U,m.t,m.end);for(let k=0;U.phase==='play'&&k<80;k++)step(U,quick);if(U.result)sum[i]+=(U.result.got[me]-U.result.got[1-me]+(U.result.by===me?6:U.result.by<0?0:-6))/8});
  }
  return pickBest(L.map((m,i)=>({...m,v:sum[i]})),m=>m.v);
}
function autoMove(S,level){const m=choose(S,level);if(m)return play(S,m.t,m.end);return draw(S)||pass(S)}

/* ---------- the line on the table ---------- */
/* Units: half a tile is 1 x 1. The first tile lies in the middle. The right arm turns down at the edge and comes back
   on the next row, the left arm does the same upwards, so tiles never move when the line grows.
   Gives [{t,x,y,a}] with the middle of every piece and its angle: 0 = left half to the left, 90 = left half on top */
function snake(line,left,wide){
  const out=Array(line.length),L=Math.max(3.5,wide/2),first=line[left];if(!first)return out;
  const one=isDouble(first.t);out[left]={t:first.t,x:0,y:0,a:one?90:0};
  for(const s of[1,-1]){ // s = 1: right arm, downwards. s = -1: the same picture turned by half
    let x=one?.5:1,y=0,d=1,turned=false;
    for(let i=left+s;i>=0&&i<line.length;i+=s){
      const dbl=isDouble(line[i].t)&&!turned,len=dbl?1:2,room=L-d*x;let px,py,a;
      if(room>=len+1){px=x+d*len/2;py=y;a=dbl?90:d>0?0:180;x+=d*len;turned=false}
      else{px=x+d*.5;py=y+.5;a=90;x+=d;y+=2;d=-d;turned=true}
      out[i]={t:line[i].t,x:s*px,y:s*py,a};
    }
  }
  // the angle is that of the half nearer to the first tile; in the left arm that is the right half, which the half turn puts right
  return out;
}
// the largest tiles with which the line, and one more tile at each end, stays on the table
function fit(line,left,W,H,max,min){
  // the next tile can be an ordinary one or a double, which lies across and needs more height
  const next=line.length?[[1,1],[1,0],[0,1],[0,0]].map(([a,b])=>[{t:a},...line,{t:b}]):[line];
  for(let u=max;;u-=2){
    const P=next.flatMap(q=>snake(q,line.length?left+1:0,W/u)),b={x0:0,x1:0,y0:0,y1:0};
    for(const p of P){const w=p.a%180?.5:1,h=p.a%180?1:.5;b.x0=Math.min(b.x0,p.x-w);b.x1=Math.max(b.x1,p.x+w);b.y0=Math.min(b.y0,p.y-h);b.y1=Math.max(b.y1,p.y+h)}
    if(u<=min||(b.x1-b.x0)*u<=W&&(b.y1-b.y0)*u<=H)return{u,wide:W/u,cx:(b.x0+b.x1)/2,cy:(b.y0+b.y1)/2,ok:(b.x1-b.x0)*u<=W+.01&&(b.y1-b.y0)*u<=H+.01};
  }
}
return{use:f=>{shuffleTiles=f},NAMES:['Mira','Otto'],newGame,nextHand,play,draw,pass,autoMove};
})();
/* ---------- Backgammon ---------- */
const BACK=(()=>{
/* Backgammon: rules, doubling cube and computer player.
   S.b[p][i] is the number of checkers player p has on point i, counted from that player's own side:
   25 = on the bar, 24 to 1 = the points on the way home, 0 = borne off. Point i of one player is point 25-i of the other. */
let die=()=>1+(Math.random()*6|0); // the game server puts a stronger one here
const startBoard=()=>{const a=Array(26).fill(0);a[24]=2;a[13]=5;a[8]=3;a[6]=5;return[a,[...a]]};
const copyB=b=>[b[0].slice(),b[1].slice()],pipCount=a=>a.reduce((s,n,i)=>s+n*i,0);

// target 1 = a single game without the cube; 3 or 5 = a match with the cube
function newGame(o){return deal({n:2,target:[3,5].includes(o.target)?o.target:1,score:[0,0],hand:0,moves:0,crawford:false,crawfordDone:false})}
function deal(S){
  // Crawford rule: the first game after somebody is one point short of the match is played without doubling
  S.crawford=S.target>1&&!S.crawfordDone&&S.score.includes(S.target-1);if(S.crawford)S.crawfordDone=true;
  const open=[];do open.push([die(),die()]);while(open[open.length-1][0]===open[open.length-1][1]);
  const d=open[open.length-1],t=d[0]>d[1]?0:1;
  Object.assign(S,{b:startBoard(),phase:'move',turn:t,open,dice:[d[t],d[1-t]],by:t,left:[d[t],d[1-t]],hist:[],start:null,cube:{v:1,own:-1},last:null,result:null});
  S.hand++;S.start=copyB(S.b);return S;
}
const nextHand=deal;
// whose decision it is: an offered double is answered by the other player
const actor=S=>S.phase==='offer'?1-S.turn:S.turn;

/* ---------- moving ---------- */
// one checker of player p from a point with one die
function fits(b,p,from,d){
  const me=b[p];if(!me[from]||me[25]&&from!==25)return false;
  const to=from-d;if(to>0)return b[1-p][25-to]<2;
  for(let i=7;i<26;i++)if(me[i])return false; // bearing off needs all checkers at home
  if(to<0)for(let i=from+1;i<7;i++)if(me[i])return false; // a higher roll than needed: only from the rearmost point
  return true;
}
function put(b,p,from,d){const to=Math.max(0,from-d),o=b[1-p];b[p][from]--;b[p][to]++;if(to&&o[25-to]===1){o[25-to]=0;o[25]++;return true}return false}
const others=(dice,d)=>{const r=dice.slice();r.splice(r.indexOf(d),1);return r};
// how many of these dice can be used
function most(b,p,dice){
  let best=0;const seen=new Set();
  (function go(b,dice,n){
    if(n>best)best=n;if(!dice.length||best===n+dice.length)return;
    const k=b[p].join()+'|'+dice.length+dice[0];if(seen.has(k))return;seen.add(k);
    for(const d of new Set(dice))for(let i=25;i>0;i--)if(best<n+dice.length&&fits(b,p,i,d)){const c=copyB(b);put(c,p,i,d);go(c,others(dice,d),n+1)}
  })(b,dice,0);
  return best;
}
// the single steps that are allowed now: as many dice as possible must be used, and the higher one if only one can be
function stepsOf(b,p,dice){
  const all=[];for(const d of new Set(dice))for(let i=25;i>0;i--)if(fits(b,p,i,d))all.push({from:i,d});
  if(dice.length<2||!all.length)return all;
  const len=all.map(m=>{const c=copyB(b);put(c,p,m.from,m.d);return 1+most(c,p,others(dice,m.d))}),top=Math.max(...len);
  let ok=all.filter((m,i)=>len[i]===top);
  if(top===1&&dice[0]!==dice[1]){const hi=Math.max(...dice),h=ok.filter(m=>m.d===hi);if(h.length)ok=h}
  return ok;
}
const steps=S=>S.phase==='move'&&S.left.length&&S.b[S.turn][0]<15?stepsOf(S.b,S.turn,S.left):[];
function roll(S){
  if(S.phase!=='roll')return false;const a=die(),b=die();
  Object.assign(S,{dice:[a,b],by:S.turn,left:a===b?[a,a,a,a]:[a,b],hist:[],start:copyB(S.b),phase:'move',last:{p:S.turn,k:'roll'}});S.moves++;return true;
}
function step(S,from,d){
  if(!steps(S).some(m=>m.from===from&&m.d===d))return false;
  const hit=put(S.b,S.turn,from,d);S.left=others(S.left,d);S.hist.push({from,d,hit});return true;
}
function undo(S){
  if(S.phase!=='move'||!S.hist.length)return false;
  const h=S.hist.slice(0,-1);S.b=copyB(S.start);S.left=S.dice[0]===S.dice[1]?Array(4).fill(S.dice[0]):[...S.dice];S.hist=[];
  for(const m of h){put(S.b,S.turn,m.from,m.d);S.left=others(S.left,m.d);S.hist.push(m)}
  return true;
}
// ends the turn; only when no more dice can be used
function commit(S){
  if(S.phase!=='move'||steps(S).length)return false;
  const p=S.turn;S.last={p,k:'move',m:S.hist};S.hist=[];S.start=null;S.left=[];S.moves++;
  if(S.b[p][0]===15)finish(S,p,kindOf(S.b,p));else{S.turn=1-p;S.phase='roll'}
  return true;
}
// a whole turn as sent by the page of an online player; nothing changes when a part of it is not allowed
function playTurn(S,list){
  if(S.phase!=='move'||!Array.isArray(list)||list.length>4)return false;
  const b=copyB(S.b),left=[...S.left],hist=[...S.hist];
  for(const m of list)if(!m||!step(S,m.from,m.d)){Object.assign(S,{b,left,hist});return false}
  if(commit(S))return true;Object.assign(S,{b,left,hist});return false;
}
// 1 = single, 2 = gammon: the loser has borne off nothing, 3 = backgammon: and still has a checker on the bar or in the winner's home
function kindOf(b,w){const l=b[1-w];if(l[0])return 1;for(let i=19;i<26;i++)if(l[i])return 3;return 2}
function finish(S,w,kind,drop=false){
  const pts=drop?S.cube.v:kind*S.cube.v;S.score[w]+=S.target>1?pts:1;S.phase='over';
  S.result={by:w,kind,drop,cube:S.cube.v,pts,win:S.score[w]>=S.target?w:-1};
}

/* ---------- the doubling cube ---------- */
const canDouble=S=>S.target>1&&S.phase==='roll'&&!S.crawford&&(S.cube.own<0||S.cube.own===S.turn)&&S.score[S.turn]+S.cube.v<S.target;
function offer(S){if(!canDouble(S))return false;S.phase='offer';S.last={p:S.turn,k:'offer'};S.moves++;return true}
function answer(S,yes){
  if(S.phase!=='offer')return false;const p=1-S.turn;S.last={p,k:yes?'take':'drop'};S.moves++;
  if(yes){S.cube={v:S.cube.v*2,own:p};S.phase='roll'}else finish(S,S.turn,1,true);
  return true;
}

/* ---------- computer player ---------- */
const PV=[0,.02,.08,.16,.26,.3,.2,.2,.1,.05,.04,.03,.03,.05,.04,.05,.07,.09,.2,.16,.3,.26,.12,.06,.03];
const ROLLS=[];for(let a=1;a<7;a++)for(let b=a;b<7;b++)ROLLS.push([a,b,a===b?1:2]);
// can player o, rolling x and y, hit a checker that lies on o's point t? "shut" are the points o cannot land on
function hits(op,shut,t,x,y){
  const bar=op[25];
  if(bar>1)return 25-x===t||25-y===t;
  if(bar===1){
    if(25-x===t&&1||25-y===t&&1)return true;
    if(x===y)return !shut[25-x]&&[1,2,3].some(n=>(op[t+n*x]>0&&t+n*x<25||t+n*x===25-x)&&clear(shut,t,x,n));
    return !shut[25-x]&&(t+y<25&&op[t+y]>0||t+y===25-x)||!shut[25-y]&&(t+x<25&&op[t+x]>0||t+x===25-y);
  }
  if(x===y){for(let n=1;n<5&&t+n*x<25;n++){if(op[t+n*x])return true;if(shut[t+n*x])return false}return false}
  return t+x<25&&op[t+x]>0||t+y<25&&op[t+y]>0||t+x+y<25&&op[t+x+y]>0&&(!shut[t+x]||!shut[t+y]);
}
const clear=(shut,t,x,n)=>{for(let k=1;k<n;k++)if(shut[t+k*x])return false;return true};
const homePoints=a=>{let n=0;for(let i=1;i<7;i++)if(a[i]>1)n++;return n};
// what player "me" may lose to the next roll of "op"
function danger(me,op){
  const blots=[];for(let i=1;i<25;i++)if(me[i]===1)blots.push(i);if(!blots.length)return 0;
  const shut=Array(26).fill(false);for(let i=1;i<25;i++)if(me[i]>1)shut[25-i]=true;
  const base=.16+.13*homePoints(op);let sum=0;
  for(const[x,y,w]of ROLLS){let worst=0;for(const i of blots){const loss=base+(25-i)*.026;if(loss>worst&&hits(op,shut,25-i,x,y))worst=loss}sum+=w*worst}
  return sum/36;
}
function shape(me,op){
  let v=0,back=0,opBack=0;for(let i=25;i>0;i--)if(op[i]){opBack=i;break}
  for(let i=1;i<25;i++){const n=me[i];if(n>1){v+=PV[i];if(n>3)v-=(n-3)*(i===6||i===13?.035:.06)}if(i>18&&n)back+=n}
  // walls in front of the other player's last checker
  let wall=0;for(let i=1;i<20;i++){if(25-opBack>=i)continue;let n=0;for(let k=0;k<6;k++)if(me[i+k]>1&&i+k<25)n++;if(n>wall)wall=n}
  v+=[0,0,.04,.12,.28,.6,1.25][wall]-back*.07;
  const h=homePoints(me);v+=op[25]*(.12+.1*h+(h===6?.8:h===5?.3:0));
  return v;
}
// roughly the log-odds that p wins, when the other player is about to roll
function value(b,p){
  const me=b[p],op=b[1-p];if(me[0]===15)return 9+kindOf(b,p);if(op[0]===15)return-9-kindOf(b,1-p);
  let x=25,y=25;while(x&&!me[x])x--;while(y&&!op[y])y--;const a=pipCount(me),c=pipCount(op);
  if(x+y<=25){const waste=(q,n)=>n+(15-q[0])*1.6+q[1]*1.1+q[2]*.4+(q[4]?0:.6)+(q[5]?0:.4)+(q[6]?0:.3),A=waste(me,a),C=waste(op,c);return 1.12*(C-A-4)/Math.sqrt(Math.max(9,(A+C)/2))-(x>6&&!me[0]&&A>C+40?.5:0)}
  return .019*(c-a-4)+shape(me,op)-shape(op,me)-danger(me,op)+.3*danger(op,me);
}
// how likely it is that "me", if losing, loses double or triple: turns needed against turns left
function lag(me,op){
  if(me[0])return 0;let need=0,out=0;for(let i=7;i<26;i++){need+=me[i]*(i-6);if(i>18)out+=me[i]*(i-18)}
  const left=Math.max((15-op[0])/2.15,pipCount(op)/8.17)+.5,f=t=>1/(1+Math.exp(-(t-left)*1.1));
  return f(need/8.17+1)+(out?.8*f(out/8.17+.5):0);
}
const sure=v=>1/(1+Math.exp(-v));
// what a position is worth in points, gammons included
function worth(b,p){
  if(b[p][0]===15)return kindOf(b,p);if(b[1-p][0]===15)return-kindOf(b,1-p);
  const w=sure(value(b,p));return w*(1+lag(b[1-p],b[p]))-(1-w)*(1+lag(b[p],b[1-p]));
}
// every different way to play the dice: [{m:[steps],b:board}]
function plays(b,p,dice){
  let best=0;const out=new Map(),seen=new Set();
  (function go(b,dice,m){
    const k=b[p].join()+'|'+b[1-p].join()+'|'+dice.join();if(seen.has(k))return;seen.add(k);let any=false;
    if(b[p][0]<15)for(const d of new Set(dice))for(let i=25;i>0;i--)if(fits(b,p,i,d)){any=true;const c=copyB(b);put(c,p,i,d);go(c,others(dice,d),[...m,{from:i,d}])}
    if(!any&&m.length>=best){if(m.length>best){best=m.length;out.clear()}out.set(b[p].join()+'|'+b[1-p].join()+(m.length===1?m[0].d:''),{m,b})}
  })(b,dice,[]);
  let L=[...out.values()];
  if(best===1&&dice.length===2&&dice[0]!==dice[1]){const hi=Math.max(...dice),h=L.filter(x=>x.m[0].d===hi);if(h.length)L=h}
  return best?L:[];
}
const full=(x,y)=>x===y?[x,x,x,x]:[x,y];
function choosePlay(S,level){
  const p=S.turn,L=plays(S.b,p,S.left);if(L.length<2)return L.length?L[0].m:[];
  const noise=level==='easy'?.55:level==='hard'?0:.05;
  for(const q of L)q.v=worth(q.b,p)+(Math.random()-.5)*2*noise;
  L.sort((a,b)=>b.v-a.v);if(level!=='hard')return L[0].m;
  // the best few are looked at again, with every roll the other player could get
  const top=L.slice(0,7).filter(q=>q.v>L[0].v-.35);
  if(top.length>1)for(const q of top){let s=0;for(const[x,y,w]of ROLLS){let r=-99;const A=q.b[p][0]===15?[]:plays(q.b,1-p,full(x,y));for(const z of A){const v=worth(z.b,1-p);if(v>r)r=v}s-=w*(A.length?r:worth(q.b,1-p))}q.w=s/36}
  return top.reduce((a,q)=>q.w>a.w?q:a).m;
}
// the chance that p, about to roll, wins. Checked against thousands of games of the computer against itself
const chance=(b,p)=>1-sure(value(b,1-p));
const wantsDouble=(S,level)=>{if(!canDouble(S)||level==='easy')return false;const c=chance(S.b,S.turn);return c>(level==='hard'?.7:.74)&&c<.93};
const wantsTake=(S,level)=>chance(S.b,S.turn)<(level==='easy'?.86:.77);
// one action of the computer, also used when somebody's time runs out
function botAct(S,level){
  if(S.phase==='offer')return answer(S,wantsTake(S,level||'normal'));
  if(S.phase==='roll')return level&&wantsDouble(S,level)?offer(S):roll(S);
  if(S.phase!=='move')return false;
  for(const m of choosePlay(S,level||'normal'))step(S,m.from,m.d);
  return commit(S);
}
return{use:f=>{die=f},NAMES:['Mira','Otto'],newGame,nextHand,roll,offer,answer,playTurn,commit,botAct,steps,actor};
})();
/* ---------- Hearts ---------- */
const HEARTS=(()=>{
/* Hearts: rules and computer players. A card is a number 0-51: suit = c/13|0, rank = c%13.
   Suits: 0 clubs, 1 diamonds, 2 spades, 3 hearts. Ranks, low to high: two … ten, jack, queen, king, ace. */
const QUEEN=36,suit=c=>c/13|0,rank=c=>c%13,cost=c=>c===QUEEN?13:suit(c)===3?1:0;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const SHOW=[0,1,2,3],sortHand=h=>h.sort((a,b)=>SHOW[suit(a)]-SHOW[suit(b)]||a-b);
// where the three cards go: left, right, across, and no passing in every fourth hand
const WAY=[1,3,2,0],wayOf=S=>WAY[(S.hand-1)%4];

const newGame=o=>deal({target:o&&o.target||100,score:[0,0,0,0],hist:[],hand:0});
function deal(S){
  const d=shuffleDeck([...Array(52).keys()]);S.hand++;
  S.hands=[0,1,2,3].map(()=>sortHand(d.splice(0,13)));
  Object.assign(S,{phase:'pass',turn:0,sent:[null,null,null,null],gave:[null,null,null,null],got:[null,null,null,null],trick:[],won:-1,count:0,broken:false,pts:[0,0,0,0],took:[0,0,0,0],seen:[],voids:[0,1,2,3].map(()=>[0,0,0,0]),last:null,lastBy:-1,result:null});
  if(!wayOf(S))begin(S);
  return S;
}
function begin(S){S.phase='play';S.turn=S.hands.findIndex(h=>h.includes(0))}
// everybody chooses three cards at the same time; they change hands when the last player has chosen
function pass(S,p,cards){
  if(S.phase!=='pass'||S.sent[p]||!Array.isArray(cards)||cards.length!==3||new Set(cards).size!==3||!cards.every(c=>S.hands[p].includes(c)))return false;
  S.sent[p]=[...cards];
  if(S.sent.every(Boolean)){
    const w=wayOf(S);S.sent.forEach((x,i)=>{S.hands[i]=S.hands[i].filter(c=>!x.includes(c))});
    S.sent.forEach((x,i)=>{const to=(i+w)%4;S.hands[to].push(...x);S.gave[i]=x;S.got[to]=sortHand([...x])});S.hands.forEach(sortHand);begin(S);
  }else S.turn=S.sent.indexOf(null);
  return true;
}
const nextHand=S=>deal(S);
function legal(S,p){
  const h=S.hands[p];
  if(!S.trick.length){
    if(!S.count)return h.filter(c=>c===0); // the two of clubs opens every hand
    const q=h.filter(c=>suit(c)!==3);return S.broken||!q.length?h:q;
  }
  const same=h.filter(c=>suit(c)===suit(S.trick[0].c));if(same.length)return same;
  if(!S.count){const q=h.filter(c=>!cost(c));if(q.length)return q}
  return h;
}
function best(S){let b=S.trick[0];for(const x of S.trick)if(suit(x.c)===suit(b.c)&&x.c>b.c)b=x;return b}
function play(S,c){
  const p=S.turn,h=S.hands[p],i=h.indexOf(c);
  if(S.phase!=='play'||S.won>=0||i<0||!legal(S,p).includes(c))return false;
  if(S.trick.length&&suit(c)!==suit(S.trick[0].c))S.voids[p][suit(S.trick[0].c)]=1;
  h.splice(i,1);S.trick.push({p,c});S.seen.push(c);if(suit(c)===3)S.broken=true;
  if(S.trick.length===4)S.won=best(S).p;else S.turn=(p+1)%4;
  return true;
}
function collect(S){
  const w=S.won;if(w<0)return;
  for(const x of S.trick){S.pts[w]+=cost(x.c);if(x.c===QUEEN)S.took[w]=13}
  S.last=S.trick;S.lastBy=w;S.trick=[];S.won=-1;S.turn=w;S.count++;
  if(!S.hands[w].length){if(S.pts[w]===26)S.phase='moon';else if(S.pts.includes(26)){S.phase='moon';S.turn=S.pts.indexOf(26)}else finish(S,[...S.pts],-1)}
}
// whoever took all 26 points chooses: 26 more for the others, or 26 less for themselves
function moon(S,add){
  if(S.phase!=='moon'||typeof add!=='boolean')return false;
  finish(S,[0,1,2,3].map(i=>add?(i===S.turn?0:26):i===S.turn?-26:0),S.turn);return true;
}
function finish(S,got,by){
  S.phase='over';got.forEach((g,i)=>S.score[i]+=g);S.hist.push(got);
  const low=Math.min(...S.score),first=S.score.filter(x=>x===low).length===1;
  // a shared lowest score means one more hand
  S.result={got,moon:by,win:Math.max(...S.score)>=S.target&&first?S.score.indexOf(low):-1};
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
// somebody else who has taken every point so far, and enough of them to worry about
function shooter(S,p){const t=S.pts.reduce((a,b)=>a+b,0);if(t<8)return-1;const q=S.pts.indexOf(t);return q===p?-1:q}
function quick(S){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const h=S.hands[p],gone=S.gone||(S.gone=new Set(S.seen)),unseen=s=>{const a=[];for(let c=s*13;c<s*13+13;c++)if(!gone.has(c)&&!h.includes(c))a.push(c);return a};
  const queenOut=!gone.has(QUEEN)&&!h.includes(QUEEN),all=S.pts[p]>=10&&S.pts[p]===S.pts.reduce((a,b)=>a+b,0),q=shooter(S,p);let b=L[0],top=-1e9;
  if(all&&S.hands[p].length<9){ // going for all the points: keep winning
    const x=S.trick.length?best(S).c:-1;
    for(const c of L){const win=x<0?unseen(suit(c)).every(u=>u<c):suit(c)===suit(x)&&c>x,v=win?100+rank(c):-cost(c)*10-rank(c);if(v>top){top=v;b=c}}
    if(top>0)return b;top=-1e9;
  }
  if(!S.trick.length){
    const U=[0,1,2,3].map(unseen);
    for(const c of L){
      const s=suit(c),u=U[s],under=u.filter(x=>x<c).length,pw=u.length?under/u.length:1,early=s<2&&u.length>=8;
      let bad=early?1:2.5;if(s===3)bad=5;if(s===2)bad=c===QUEEN?20:queenOut&&c>QUEEN?12:2;
      if(!u.length)bad+=S.hands[p].length>1?4:0; // nobody else has this suit, so everybody throws points on it
      let v=-pw*bad-h.filter(x=>suit(x)===s).length*.12;if(early)v+=rank(c)*.12;
      if(s===2&&queenOut&&c<QUEEN)v+=1.2; // low spades drive out the queen
      if(q>=0&&s===3)v+=2;
      if(v>top){top=v;b=c}
    }
    return b;
  }
  const lead=suit(S.trick[0].c),w=best(S),last=S.trick.length===3,pile=S.trick.reduce((a,x)=>a+cost(x.c),0);
  if(suit(L[0])===lead){
    const under=L.filter(c=>c<w.c),over=L.filter(c=>c>w.c);
    if(q>=0&&pile&&over.length&&(last||w.p===q)&&pile<13&&!(over.length===1&&over[0]===QUEEN))return Math.max(...over.filter(c=>c!==QUEEN)); // a few points now stop the other player from taking them all
    if(under.length){if(under.includes(QUEEN)&&w.p!==q)return QUEEN;const x=under.filter(c=>c!==QUEEN);return x.length?Math.max(...x):QUEEN}
    const safe=over.filter(c=>c!==QUEEN);if(!safe.length)return QUEEN;
    if(last||!S.count)return Math.max(...safe); // the trick is ours anyway
    const still=unseen(lead).length;
    if(lead===2&&queenOut)return Math.min(...safe);
    return lead<2&&still>=7&&!pile?Math.max(...safe):Math.min(...safe);
  }
  for(const c of L){ // cannot follow: get rid of something dangerous
    const s=suit(c),n=h.filter(x=>suit(x)===s).length;
    let v=rank(c)+(6-n)*.7;if(s===3)v+=6;if(c===QUEEN)v=60;if(s===2&&c>QUEEN&&(queenOut||h.includes(QUEEN)))v=34+rank(c);
    if(q>=0&&w.p===q&&cost(c))v-=70; // no presents for somebody who wants all the points
    if(v>top){top=v;b=c}
  }
  return b;
}
// deal the cards p cannot see at random, respecting what the others have shown and what p passed on
function imagine(S,p){
  const known={};if(S.gave[p])for(const c of S.gave[p])if(!S.seen.includes(c))known[c]=(p+wayOf(S))%4;
  const un=[];for(let c=0;c<52;c++)if(!S.seen.includes(c)&&!S.hands[p].includes(c)&&known[c]==null)un.push(c);
  for(let go=0;;go++){
    const h=S.hands.map((x,i)=>i===p?[...x]:[]),need=S.hands.map((x,i)=>i===p?0:x.length);
    for(const c in known){h[known[c]].push(+c);need[known[c]]--}
    const can=c=>[0,1,2,3].filter(i=>i!==p&&need[i]>0&&(go>30||!S.voids[i][suit(c)])),open=[0,1,2,3].map(s=>can(s*13).length);let ok=true;
    for(const c of mix([...un]).sort((a,b)=>open[suit(a)]-open[suit(b)])){
      const o=can(c);if(!o.length){ok=false;break}
      let r=Math.random()*o.reduce((a,i)=>a+need[i],0),to=o[0];for(const i of o)if((r-=need[i])<0){to=i;break}
      h[to].push(c);need[to]--;
    }
    if(ok)return{...S,hands:h,gone:null};
  }
}
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),trick:[...T.trick],seen:[...T.seen],pts:[...T.pts],took:[...T.took],voids:T.voids.map(v=>[...v]),score:[0,0,0,0],hist:[],gone:null});
// play an imagined hand to its end. Good when the others have points, bad when p has them
function playOut(T,p){
  T.gone=new Set(T.seen);
  while(T.phase==='play'){if(T.won>=0)collect(T);else{const c=quick(T);play(T,c);T.gone.add(c)}}
  const m=T.pts.indexOf(26);return m<0?-T.pts[p]+(26-T.pts[p])/12:m===p?28:-26;
}
const DEALS={easy:0,normal:8,hard:36};
function chooseCard(S,level){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const n=DEALS[level]??8;
  if(!n)return Math.random()<.22?L[Math.random()*L.length|0]:quick({...S,gone:null});
  const sum=L.map(()=>0),first=quick({...S,gone:null});
  for(let k=0;k<n;k++){const T=imagine(S,p);L.forEach((c,i)=>{const U=copy(T);play(U,c);sum[i]+=playOut(U,p)})}
  sum[L.indexOf(first)]+=n*.5; // between equals, the natural card
  return L[sum.indexOf(Math.max(...sum))];
}
// three cards to pass: the dangerous ones, and short suits that can be emptied
function choosePass(S,p,level){
  const h=[...S.hands[p]],out=[],n=s=>h.filter(c=>suit(c)===s).length;
  if(level==='easy')return mix(h.sort((a,b)=>rank(b)-rank(a)).slice(0,6)).slice(0,3);
  // a hand full of winners is worth keeping together
  const tops=h.filter(c=>rank(c)>=10).length,hh=h.filter(c=>suit(c)===3),brave=level==='hard'&&tops>=7&&hh.length>=5&&hh.includes(51)&&hh.includes(50);
  if(brave)return h.sort((a,b)=>rank(a)-rank(b)+(suit(a)===3?8:0)-(suit(b)===3?8:0)).slice(0,3);
  while(out.length<3){
    const low=h.filter(c=>suit(c)===2&&c<QUEEN).length;let b=0,top=-1e9;
    for(const c of h){
      const s=suit(c),r=rank(c),left=3-out.length;let v;
      if(s===2)v=c===QUEEN?(low<4?90:-5):c>QUEEN?(low<4&&!h.includes(QUEEN)||low<3?70+r:2):-12-r*.1;
      else if(s===3)v=r>=8?24+r*2:r>=5?10+r:-4;
      else v=r*2+(n(s)<=left?20:n(s)<=left+1?6:0)-(r<3?6:0);
      if(v>top){top=v;b=c}
    }
    h.splice(h.indexOf(b),1);out.push(b);
  }
  return out;
}
// 26 for everyone else, unless that would end the game with somebody else ahead
function chooseMoon(S){const p=S.turn,o=S.score.filter((_,i)=>i!==p).map(x=>x+26);return Math.max(...o)<S.target||S.score[p]<Math.min(...o)}
function autoMove(S,level){
  if(S.phase==='pass')pass(S,S.turn,choosePass(S,S.turn,level));else if(S.phase==='moon')moon(S,chooseMoon(S));else if(S.phase==='play'&&S.won<0)play(S,chooseCard(S,level));
}
return{use:f=>{shuffleDeck=f},NAMES:['Mira','Otto','Nora','Leo'],newGame,nextHand,pass,play,collect,moon,choosePass,autoMove};
})();
/* ---------- Cribbage ---------- */
const CRIBB=(()=>{
/* Cribbage for two. Cards 0-51 = suit*13+rank; suits: clubs, diamonds, spades, hearts; ranks 0-12 = ace (low) to king.
   phases: cut (who deals), discard, play, show, done (hand over), over (game over) */
let shuffleDeck=a=>{for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a};
const rankOf=c=>c%13,suitOf=c=>c/13|0,worth=c=>Math.min(10,c%13+1),JACK=10;

/* ---------- counting ---------- */
// every single way to score, so that it can be shown: {k:kind, c:cards, n:points}
function count(hand,starter,crib=false){
  const all=starter==null?[...hand]:[...hand,starter],out=[],N=all.length;
  for(let m=1;m<1<<N;m++){const c=all.filter((_,i)=>m>>i&1);if(c.length>1&&c.reduce((s,x)=>s+worth(x),0)===15)out.push({k:'15',c,n:2})}
  const by=new Map();for(const c of all)by.set(rankOf(c),[...(by.get(rankOf(c))||[]),c]);
  for(const c of by.values())if(c.length>1)out.push({k:'pair',c,n:c.length*(c.length-1)}); // 2, 6 or 12
  for(let a=0;a<13;a++){
    if(!by.has(a)||by.has(a-1))continue;let z=a;while(by.has(z+1))z++;if(z-a<2)continue;
    let runs=[[]];for(let r=a;r<=z;r++)runs=runs.flatMap(q=>by.get(r).map(c=>[...q,c]));
    for(const c of runs)out.push({k:'run',c,n:c.length});
  }
  if(hand.length===4&&hand.every(c=>suitOf(c)===suitOf(hand[0]))){
    if(starter!=null&&suitOf(starter)===suitOf(hand[0]))out.push({k:'flush',c:all,n:5});else if(!crib)out.push({k:'flush',c:[...hand],n:4});
  }
  if(starter!=null)for(const c of hand)if(rankOf(c)===JACK&&suitOf(c)===suitOf(starter))out.push({k:'nobs',c:[c],n:1});
  return out;
}
const total=a=>a.reduce((s,x)=>s+x.n,0);
// what the last card of the row scores during the play
function pegPoints(row){
  const out=[],sum=row.reduce((s,c)=>s+worth(c),0);
  if(sum===15)out.push({k:'15',c:[...row],n:2});if(sum===31)out.push({k:'31',c:[...row],n:2});
  let same=1;while(same<row.length&&rankOf(row[row.length-1-same])===rankOf(row.at(-1)))same++;
  if(same>1)out.push({k:'pair',c:row.slice(-same),n:same*(same-1)});
  for(let n=row.length;n>2;n--){const c=row.slice(-n),r=c.map(rankOf);if(new Set(r).size===n&&Math.max(...r)-Math.min(...r)===n-1){out.push({k:'run',c,n});break}}
  return out;
}

/* ---------- the game ---------- */
function newGame({target=121}={}){
  const S={target,score:[0,0],back:[0,0],n:0,hist:[],tally:[0,1].map(()=>({play:0,hand:0,crib:0})),hand:0,dealer:0,phase:'cut',turn:0,cut:null,result:null};
  let d;do{d=shuffleDeck([...Array(52).keys()])}while(rankOf(d[0])===rankOf(d[1])); // a tie is cut again
  S.cut=[d[0],d[1]];S.dealer=rankOf(d[0])<rankOf(d[1])?0:1;deal(S);return S;
}
function deal(S){
  const d=shuffleDeck([...Array(52).keys()]),pone=1-S.dealer;S.hand++;
  S.hands=[[],[]];S.hands[pone]=d.slice(0,6);S.hands[S.dealer]=d.slice(6,12);for(const h of S.hands)h.sort((a,b)=>rankOf(a)-rankOf(b)||a-b);
  S.pause=null;S.stock=d.slice(12);S.sent=[false,false];S.kept=[null,null];S.crib=[];S.starter=null;S.row=[];S.sum=0;S.played=[];S.said=[false,false];S.lastBy=-1;
  S.show=null;S.last=null;S.log=[];S.phase='discard';S.turn=pone;S.result=null;
}
const nextHand=S=>{if(S.phase!=='done')return false;S.n++;S.dealer=1-S.dealer;deal(S);return true};
// moves the peg. The game is over the moment somebody reaches the target, whatever is still to come
function peg(S,p,n,src='play'){
  if(!n||S.phase==='over')return S.phase==='over';
  S.back[p]=S.score[p];S.score[p]=Math.min(S.target,S.score[p]+n);S.tally[p][src]+=S.score[p]-S.back[p];
  if(S.score[p]>=S.target){S.phase='over';S.hist.push([...S.score]);S.result={win:p,skunk:S.target===121?(S.score[1-p]<61?2:S.score[1-p]<91?1:0):0};return true}
  return false;
}
function discard(S,p,cards){
  if(S.phase!=='discard'||S.sent[p]||!Array.isArray(cards)||cards.length!==2||cards[0]===cards[1]||!cards.every(c=>S.hands[p].includes(c)))return false;
  S.hands[p]=S.hands[p].filter(c=>!cards.includes(c));S.crib.push(...cards);S.sent[p]=true;S.n++;S.turn=1-p;
  if(!S.sent[0]||!S.sent[1])return true;
  S.kept=S.hands.map(h=>[...h]);S.crib.sort((a,b)=>rankOf(a)-rankOf(b)||a-b);S.starter=S.stock[0];S.phase='play';S.turn=1-S.dealer;S.last={p:-1,k:'cut',c:S.starter,got:[]};
  if(rankOf(S.starter)===JACK){S.last={p:S.dealer,k:'cut',c:S.starter,got:[{k:'heels',c:[S.starter],n:2}]};peg(S,S.dealer,2)}
  return true;
}
const canPlay=(S,c)=>S.sum+worth(c)<=31;
const legal=(S,p)=>S.phase==='play'&&S.turn===p?S.hands[p].filter(c=>canPlay(S,c)):[];
const canGo=(S,p)=>S.phase==='play'&&S.turn===p&&!S.hands[p].some(c=>canPlay(S,c));
function fresh(S){S.row=[];S.sum=0;S.said=[false,false]}
// the hand is played out: on to the counting
function toShow(S){if(S.phase==='play'){S.phase='show';S.show={at:0,items:null,p:1-S.dealer};S.turn=1-S.dealer;lay(S)}}
function play(S,c){
  const p=S.turn;if(S.phase!=='play'||!S.hands[p].includes(c)||!canPlay(S,c))return false;
  if(S.sum===0&&S.row.length)fresh(S);
  S.hands[p]=S.hands[p].filter(x=>x!==c);S.row.push(c);S.sum+=worth(c);S.played.push({c,p});S.lastBy=p;S.n++;
  const got=pegPoints(S.row),end=!S.hands[0].length&&!S.hands[1].length;
  const q=1-p,alone=!end&&S.sum!==31&&(S.said[q]||!S.hands[q].length),stop=alone&&!S.hands[p].some(x=>canPlay(S,x));
  if(end&&S.sum!==31)got.push({k:'last',c:[c],n:1});if(stop)got.push({k:'go',c:[],n:1});
  S.last={p,k:'card',c,got,sum:S.sum};if(peg(S,p,total(got)))return true;
  if(end){S.pause='show';return true}
  if(S.sum===31||stop){S.pause='row';S.turn=S.hands[q].length?q:p;return true}
  // the other one goes on, unless "go" was said or there are no cards left
  S.turn=alone?p:q;return true;
}
// "go": no card fits. The other player goes on alone if possible; the last card then earns a point
function go(S){
  const p=S.turn;if(!canGo(S,p)||S.pause)return false;
  S.said[p]=true;S.n++;S.last={p,k:'go',got:[],sum:S.sum};
  const q=1-p;
  if(S.hands[q].some(c=>canPlay(S,c))&&!S.said[q]){S.turn=q;return true}
  const w=S.lastBy;S.last.got=[{k:'go',c:[],n:1}];S.last.to=w;if(peg(S,w,1))return true;
  S.pause='row';S.turn=S.hands[1-w].length?1-w:w;return true;
}
// after 31, after "go" or after the last card everybody looks for a moment; then it goes on
function goOn(S){if(!S.pause||S.phase!=='play')return false;S.n++;const w=S.pause;S.pause=null;if(w==='show')toShow(S);else fresh(S);return true}
// counts in the right order: the player who did not deal, the dealer, the crib
const PARTS=S=>[{p:1-S.dealer,cards:S.kept[1-S.dealer],crib:false},{p:S.dealer,cards:S.kept[S.dealer],crib:false},{p:S.dealer,cards:S.crib,crib:true}];
function lay(S){const x=PARTS(S)[S.show.at],items=count(x.cards,S.starter,x.crib),n=total(items);S.show={at:S.show.at,p:x.p,crib:x.crib,cards:[...x.cards],items,n};S.log.push({p:x.p,crib:x.crib,n});S.last={p:x.p,k:'show',got:items};peg(S,x.p,n,x.crib?'crib':'hand')}
function nextShow(S){if(S.phase!=='show')return false;S.n++;if(S.show.at<2){S.show.at++;lay(S);return true}S.phase='done';S.hist.push([...S.score]);return true}

/* ---------- the computer ---------- */
function cribGuess(a,b){
  const x=rankOf(a),y=rankOf(b),d=Math.abs(x-y);let v=3.600;
  if(x===y)v+=2.200;if(worth(a)+worth(b)===15)v+=2;if(x===4)v+=1.300;if(y===4)v+=1.300;if(d===1)v+=1;else if(d===2)v+=.5;if(worth(a)+worth(b)===5)v+=.8;if(suitOf(a)===suitOf(b))v+=.15;if(x===JACK||y===JACK)v+=.2;if(d>6)v-=.5;
  return v;
}
// which two cards to give away: the average of the four kept over every starter, plus or minus the crib
function chooseDiscard(S,p,level='normal'){
  const h=S.hands[p],mine=S.dealer===p;let best=null;
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
    const out=[h[i],h[j]],keep=h.filter(c=>!out.includes(c));let v;
    if(level==='easy')v=total(count(keep,null))+Math.random()*5;
    else{
      let s=0,n=0;for(let c=0;c<52;c++)if(!h.includes(c)){s+=total(count(keep,c));n++}
      v=s/n+(mine?1:-1)*cribGuess(...out)*(level==='hard'?1:.6)+(level==='hard'?.12*keep.filter(c=>worth(c)<5).length:Math.random()*3);
    }
    if(!best||v>best.v)best={v,out};
  }
  return best.out;
}
function chooseCard(S,p,level='normal'){
  const can=legal(S,p);if(can.length<2)return can[0]??null;if(level==='easy'&&Math.random()<.35)return can[Math.random()*can.length|0];
  const row=S.sum===0?[]:S.row,seen=new Set([...S.hands[p],...S.played.map(x=>x.c),S.starter]);let best=null;
  for(const c of can){
    const r=[...row,c],sum=S.sum+worth(c);let v=total(pegPoints(r))*(level==='easy'?1:1.1);
    if(level!=='easy'){
      // what the other player could make of it, over all cards that may be in that hand
      let risk=0,n=0,back=0;if(!S.said[1-p]&&S.hands[1-p].length!==0&&sum<31)for(let x=0;x<52;x++)if(!seen.has(x)){n++;if(sum+worth(x)<=31){const t=total(pegPoints([...r,x]));risk+=t;if(level==='hard'&&t&&S.hands[p].some(y=>y!==c&&sum+worth(x)+worth(y)<=31&&total(pegPoints([...r,x,y]))>t))back+=1}}
      const held=Math.min(4,S.hands[1-p].length||4);if(n)v-=risk/n*held*.75-back/n*held*.5;
      if(!row.length){if(worth(c)===5)v-=1;else if(worth(c)<5)v+=.5;if(S.hands[p].filter(x=>rankOf(x)===rankOf(c)).length>1)v+=.5}
      else if(sum===21)v-=.6;
      v+=worth(c)*.02;if(level==='normal')v+=Math.random()*1.3;
    }
    if(!best||v>best.v)best={v,c};
  }
  return best.c;
}
// one step for whoever's turn it is
function autoMove(S,level='normal'){
  if(S.phase==='discard'){const p=S.turn;return discard(S,p,chooseDiscard(S,p,level))}
  if(S.pause)return goOn(S);
  if(S.phase==='play')return canGo(S,S.turn)?go(S):play(S,chooseCard(S,S.turn,level));
  if(S.phase==='show')return nextShow(S);
  return false;
}
return{use:f=>{shuffleDeck=f},NAMES:['Mira','Otto'],newGame,nextHand,discard,play,go,nextShow,chooseDiscard,autoMove};
})();
/* ---------- Șeptică ---------- */
const SEPT=(()=>{
/* Șeptică: rules and computer players. A card is a number 0-31: suit = c>>3, rank = c&7.
   Ranks: 0 seven, 1 eight, 2 nine, 3 jack, 4 queen, 5 king, 6 ten, 7 ace. Tens and aces are worth a point each. */
const suit=c=>c>>3,rank=c=>c&7,worth=c=>rank(c)>5?1:0,team=p=>p%2;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const sortHand=h=>h.sort((a,b)=>rank(a)-rank(b)||a-b);

function newGame(o){const n=o.n===4?4:2;return deal({n,target:o.target||3,score:[0,0],dealer:Math.random()*n|0,hand:0,hist:[]})}
function deal(S){
  const d=shuffleDeck([...Array(32).keys()]);
  S.hands=Array.from({length:S.n},()=>sortHand(d.splice(0,4)));S.stock=d;S.hand++;
  const lead=(S.dealer+1)%S.n;
  return Object.assign(S,{phase:'play',lead,turn:lead,trick:[],top:-1,more:false,won:-1,pts:[0,0],seen:[],last:null,result:null});
}
const nextHand=S=>{S.dealer=(S.dealer+1)%S.n;return deal(S)};
const led=S=>S.trick.length?rank(S.trick[0].c):-1;
const cuts=(S,c)=>S.trick.length>0&&(rank(c)===0||rank(c)===led(S)); // a seven, or the rank that was led
const onTable=S=>S.trick.reduce((a,x)=>a+worth(x.c),0);
// any card may be played, except when the leader goes on: that takes a card that cuts
const legal=(S,p)=>S.phase!=='play'||S.won>=0||S.turn!==p?[]:S.more?S.hands[p].filter(c=>cuts(S,c)):S.hands[p];
function play(S,c){
  const p=S.turn;if(!legal(S,p).includes(c))return false;
  const cut=cuts(S,c);S.hands[p].splice(S.hands[p].indexOf(c),1);S.trick.push({p,c,cut});S.seen.push(c);
  if(S.trick.length===1||cut)S.top=p;
  S.more=false;
  if(S.trick.length%S.n)S.turn=(p+1)%S.n;
  else if(team(S.top)!==team(S.lead)&&S.hands[S.lead].some(x=>cuts(S,x))){S.more=true;S.turn=S.lead}
  else S.won=S.top;
  return true;
}
// the leader does not go on
function stop(S){if(!S.more||S.won>=0)return false;S.more=false;S.won=S.top;return true}
// the winner takes the cards, draws first and leads. Everybody draws back to four while there are cards
function collect(S){
  const w=S.won;if(w<0)return false;
  S.pts[team(w)]+=onTable(S);S.last=S.trick;S.trick=[];S.won=S.top=-1;S.lead=S.turn=w;
  for(let i=0;S.stock.length&&S.hands.some(h=>h.length<4);i++){const h=S.hands[(w+i)%S.n];if(h.length<4)h.push(S.stock.pop())}
  S.hands.forEach(sortHand);if(!S.hands[w].length)finish(S);return true;
}
function finish(S){
  const[a,b]=S.pts,got=a>b?0:b>a?1:-1;S.phase='over';if(got>=0)S.score[got]++;S.hist.push([a,b]);
  S.result={got,win:got>=0&&S.score[got]>=S.target?got:-1};
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
// a quick sensible card, used to play imagined hands to the end. -1: leave the cards
function quick(S){
  const p=S.turn,h=legal(S,p),mine=S.top>=0&&team(S.top)===team(p),v=onTable(S);
  const same=c=>S.hands[p].filter(x=>rank(x)===rank(c)).length;
  const keep=c=>rank(c)===0?9:worth(c)*5; // what it costs to part with a card
  const least=f=>h.reduce((b,c)=>f(c)<f(b)?c:b);
  if(S.more){const c=least(keep);return v+worth(c)>0?c:-1}
  if(!S.trick.length)return least(c=>keep(c)-(rank(c)?same(c)-1:0)*1.5);
  const end=S.trick.length%S.n===S.n-1,cut=h.filter(c=>cuts(S,c)),other=h.filter(c=>!cuts(S,c));
  if(mine){ // the partner is taking the cards: add a point when that looks safe
    const gift=other.find(c=>worth(c));if(gift!=null&&(end||rank(S.trick[S.trick.length-1].c)===0))return gift;
    return other.length?other.reduce((b,c)=>keep(c)<keep(b)?c:b):least(keep);
  }
  if(cut.length){const c=cut.reduce((b,x)=>(rank(x)?0:1)<(rank(b)?0:1)?x:b);if(v>0||worth(c)||rank(c)&&end||!other.length)return c}
  return other.length?other.reduce((b,c)=>keep(c)<keep(b)?c:b):least(keep);
}
const clone=S=>({...S,hands:S.hands.map(h=>[...h]),stock:[...S.stock],trick:[...S.trick],seen:[...S.seen],pts:[...S.pts],score:[0,0],hist:[],target:99});
// deal the cards p cannot see at random
function imagine(S,p){
  const un=[];for(let c=0;c<32;c++)if(!S.seen.includes(c)&&!S.hands[p].includes(c))un.push(c);mix(un);
  return{n:S.n,target:99,score:[0,0],hist:[],phase:'play',lead:S.lead,turn:S.turn,top:S.top,more:S.more,won:-1,pts:[...S.pts],trick:[...S.trick],seen:[...S.seen],
    hands:S.hands.map((h,i)=>i===p?[...h]:un.splice(0,h.length)),stock:un.splice(0,S.stock.length)};
}
function playOut(T){while(T.phase==='play'){if(T.won>=0)collect(T);else{const c=quick(T);c<0?stop(T):play(T,c)}}return T}
const DEALS={easy:0,normal:14,hard:90};
function chooseCard(S,level){
  const p=S.turn,t=team(p),L=legal(S,p).filter((c,i,a)=>a.findIndex(x=>rank(x)===rank(c))===i),o=S.more?[...L,-1]:L; // suits make no difference
  if(o.length<2)return o[0];
  if(!DEALS[level])return Math.random()<.25?o[Math.random()*o.length|0]:quick(S);
  const sum=o.map(()=>0);
  for(let k=0;k<DEALS[level];k++){const T=imagine(S,p);o.forEach((c,i)=>{const U=clone(T);c<0?stop(U):play(U,c);playOut(U);const d=U.pts[t]-U.pts[1-t];sum[i]+=d+Math.sign(d)*3-(c>=0&&rank(c)===0?.05:0)})}
  return o[sum.indexOf(Math.max(...sum))];
}
function autoMove(S,level){if(S.phase!=='play')return false;if(S.won>=0)return collect(S);const c=chooseCard(S,level);return c<0?stop(S):play(S,c)}
return{use:f=>{shuffleDeck=f},NAMES:['Mira','Otto','Nora','Leo'],newGame,nextHand,play,stop,collect,autoMove};
})();
/* ---------- Checkers ---------- */
const CHECK=(()=>{
/* Checkers: the rules and the computer player, without any drawing. The page, the server and the tests use the same file.
   The board has 64 squares, row by row from the top. Player 0 sits at the bottom and moves up.
   1 is a checker and 2 a king of player 0, -1 and -2 are those of player 1. A move is {path:[from, every square it lands on], caps:[captured squares]} */
const BOTS=['Alma','Bruno','Clara','Emil','Frida','Hugo'];
let rnd=Math.random;
const own=(v,p)=>p?v<0:v>0,STEP=[-9,-7,7,9],colOf=q=>q&7;
const next=(q,d)=>{const t=q+d;return t<0||t>63||Math.abs(colOf(t)-colOf(q))!==1?-1:t};
const dirs=(v,p)=>Math.abs(v)===2?STEP:p?[7,9]:[-9,-7];
const startBoard=()=>Array.from({length:64},(_,q)=>((q>>3)+colOf(q))%2===0?0:q<24?-1:q>39?1:0);
// all moves of a player. When something can be captured, only captures are allowed, and each has to be played to its end
function legal(b,p,fly){
  const out=[];
  for(let q=0;q<64;q++)if(own(b[q],p)){
    const v=b[q],D=dirs(v,p),far=fly&&Math.abs(v)===2;b[q]=0;
    (function jump(at,path,caps){
      let more=false;
      for(const d of D){
        let o=next(at,d);if(far)while(o>=0&&!b[o])o=next(o,d);
        if(o<0||!own(b[o],1-p)||caps.includes(o))continue; // a captured checker stays on the board until the move is over
        for(let t=next(o,d);t>=0&&!b[t];t=far?next(t,d):-1){more=true;const c=[...caps,o],w=[...path,t];
          if(Math.abs(v)===1&&(t>>3)===(p?7:0))out.push({path:w,caps:c});else jump(t,w,c)}
      }
      if(!more&&caps.length)out.push({path,caps});
    })(q,[q],[]);
    b[q]=v;
  }
  if(out.length)return out;
  for(let q=0;q<64;q++)if(own(b[q],p)){const v=b[q],far=fly&&Math.abs(v)===2;for(const d of dirs(v,p))for(let t=next(q,d);t>=0&&!b[t];t=far?next(t,d):-1)out.push({path:[q,t],caps:[]})}
  return out;
}
// plays a move on a board and tells whether a checker became a king
function put(b,m){const a=m.path[0],z=m.path[m.path.length-1];let v=b[a];b[a]=0;for(const c of m.caps)b[c]=0;const up=Math.abs(v)===1&&(z>>3)===(v>0?0:7);b[z]=up?v*2:v;return up}
const count=(b,p)=>b.reduce((n,v)=>n+(own(v,p)?1:0),0);

/* ---------- a game ---------- */
const keyOf=S=>S.b.join('')+S.turn;
function newGame({fly=false,first=-1}={}){const f=first<0?rnd()*2|0:first;return setUp({fly:!!fly,hand:1},f)}
function setUp(S,first){Object.assign(S,{b:startBoard(),first,turn:first,phase:'play',moves:0,quiet:0,seen:{},last:null,result:null});S.seen[keyOf(S)]=1;return S}
function nextHand(S){S.hand++;return setUp(S,1-S.first)}
const moves=S=>S.phase==='play'?legal(S.b,S.turn,S.fly):[];
const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function play(S,path){
  if(!Array.isArray(path)||S.phase!=='play')return false;const m=moves(S).find(x=>same(x.path,path));if(!m)return false;
  const p=S.turn,man=Math.abs(S.b[path[0]])===1,up=put(S.b,m);S.last={p,path:m.path,caps:m.caps,up};S.moves++;S.turn=1-p;
  if(man||m.caps.length){S.quiet=0;S.seen={}}else S.quiet++;
  const k=keyOf(S);S.seen[k]=(S.seen[k]||0)+1;
  if(!legal(S.b,S.turn,S.fly).length)finish(S,p,count(S.b,1-p)?'stuck':'all');
  else if(S.seen[k]>=3)finish(S,-1,'again');else if(S.quiet>=80)finish(S,-1,'quiet');
  return true;
}
function finish(S,win,why){S.phase='over';S.result={win,why}}

/* ---------- the computer: looks ahead, further on Hard. The number of positions is limited, so that it never takes long ---------- */
function value(b,p,fly){ // for player p
  let s=0,n=0,k=0,men=[0,0];const K=fly?290:165;
  for(let q=0;q<64;q++){const v=b[q];if(!v)continue;const a=v<0,r=a?q>>3:7-(q>>3),c=colOf(q);men[+a]++;n++;
    const w=Math.abs(v)===2?K+(c>1&&c<6&&r>1&&r<6?8:0):100+r*r*.9+(r===0?9:0)+(c>1&&c<6?3:0);s+=a?-w:w;if(Math.abs(v)===2)k++}
  if(men[0]!==men[1]){ // who is ahead likes to swap and, with kings, to come closer
    const g=men[0]>men[1]?1:-1;s+=g*(24-n)*3;
    if(k&&n<9){let d=0,m=0;for(let q=0;q<64;q++)if(b[q]>0)for(let t=0;t<64;t++)if(b[t]<0){d+=Math.max(Math.abs((q>>3)-(t>>3)),Math.abs(colOf(q)-colOf(t)));m++}s-=g*d/m*4}
  }
  return p?-s:s;
}
let left=0;
function look(b,p,fly,deep,lo,hi,ply){
  if(--left<0)return value(b,p,fly);
  const ms=legal(b,p,fly);if(!ms.length)return-9000+ply;
  if(deep<=0&&!ms[0].caps.length||ply>24)return value(b,p,fly);
  if(ms.length>1)ms.sort((x,y)=>y.caps.length-x.caps.length);
  for(const m of ms){const c=b.slice();put(c,m);const v=-look(c,1-p,fly,deep-1,-hi,-lo,ply+1);if(v>lo){lo=v;if(lo>=hi)break}}
  return lo;
}
const SKILL={easy:[1,60,4e3],normal:[3,14,8e3],hard:[12,1.5,3e4]}; // how many moves ahead, how much chance is in it, how many positions
function choose(S,level='normal'){
  const ms=moves(S);if(ms.length<2)return ms[0]||null;
  const[deep,noise,most]=SKILL[level]||SKILL.normal,p=S.turn;left=most;
  let list=ms.map(m=>({m,v:0,r:(rnd()-.5)*2*noise})),best=list;
  for(let d=1;d<=deep;d++){
    const now=[];let lo=-1e5;
    for(const x of list){const c=S.b.slice();put(c,x.m);const man=Math.abs(S.b[x.m.path[0]])===1||x.m.caps.length;
      let v=-look(c,1-p,S.fly,d-1,-1e5,-(lo-2*noise),1);if(left<0)break;
      if(!man&&(S.seen[c.join('')+(1-p)]||0)>=1)v=v*.5; // a position seen before leads to a draw
      now.push({...x,v:v+x.r});if(v>lo)lo=v}
    if(left<0&&now.length<list.length)break;
    list=best=now.sort((a,b)=>b.v-a.v);if(best[0].v>8000||best[0].v<-8000)break;
  }
  return best[0].m;
}
function autoMove(S,level){const m=choose(S,level);return!!m&&play(S,m.path)}
return{use:f=>{rnd=f},NAMES:BOTS,newGame,nextHand,play,autoMove};
})();
/* ---------- Spades ---------- */
const SPADE=(()=>{
/* Spades: rules and computer players. A card is a number 0-51: suit = c/13|0, rank = c%13.
   Suits: 0 clubs, 1 diamonds, 2 spades, 3 hearts. Ranks, low to high: two … ten, jack, queen, king, ace.
   Players 0 and 2 are partners, and so are 1 and 3. Pair = player%2. */
const TR=2,suit=c=>c/13|0,rank=c=>c%13;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const SHOW=[0,1,3,2],sortHand=h=>h.sort((a,b)=>SHOW[suit(a)]-SHOW[suit(b)]||a-b); // spades at the right end
const NIL=100,BAGS=10,FLOOR=-200;

const newGame=o=>deal({target:o&&o.target||500,score:[0,0],bags:[0,0],hist:[],hand:0,dealer:Math.random()*4|0});
function deal(S){
  const d=shuffleDeck([...Array(52).keys()]);S.hand++;S.dealer=(S.dealer+1)%4;
  S.hands=[0,1,2,3].map(()=>sortHand(d.splice(0,13)));
  Object.assign(S,{phase:'bid',turn:(S.dealer+1)%4,bids:[null,null,null,null],tricks:[0,0,0,0],trick:[],won:-1,count:0,broken:false,seen:[],voids:[0,1,2,3].map(()=>[0,0,0,0]),last:null,lastBy:-1,result:null});
  return S;
}
const nextHand=S=>deal(S);
// the player after the dealer bids first and leads to the first trick
function bid(S,n){
  if(S.phase!=='bid'||!Number.isInteger(n)||n<0||n>13)return false;
  S.bids[S.turn]=n;S.turn=(S.turn+1)%4;if(S.bids.every(x=>x!=null))S.phase='play';return true;
}
function legal(S,p){
  const h=S.hands[p];
  if(!S.trick.length){const q=h.filter(c=>suit(c)!==TR);return S.broken||!q.length?h:q}
  const same=h.filter(c=>suit(c)===suit(S.trick[0].c));return same.length?same:h;
}
const beats=(a,b)=>suit(a)===suit(b)?a>b:suit(a)===TR; // a is played after b
function best(S){let b=S.trick[0];for(const x of S.trick)if(x!==b&&beats(x.c,b.c))b=x;return b}
function play(S,c){
  const p=S.turn,h=S.hands[p],i=h.indexOf(c);
  if(S.phase!=='play'||S.won>=0||i<0||!legal(S,p).includes(c))return false;
  if(S.trick.length&&suit(c)!==suit(S.trick[0].c))S.voids[p][suit(S.trick[0].c)]=1;
  h.splice(i,1);S.trick.push({p,c});S.seen.push(c);if(suit(c)===TR)S.broken=true;
  if(S.trick.length===4)S.won=best(S).p;else S.turn=(p+1)%4;
  return true;
}
function collect(S){
  const w=S.won;if(w<0)return;
  S.tricks[w]++;S.last=S.trick;S.lastBy=w;S.trick=[];S.won=-1;S.turn=w;S.count++;
  if(!S.hands[w].length)finish(S);
}
// what a pair gets for the hand, before the bags are counted
function pairResult(bids,tricks,t){
  const a=[t,t+2],bid=bids[a[0]]+bids[a[1]],took=tricks[a[0]]+tricks[a[1]],over=Math.max(0,took-bid);
  let nil=0;for(const p of a)if(bids[p]===0)nil+=tricks[p]?-NIL:NIL;
  return{bid,took,nil,made:took>=bid,over:took>=bid?over:0,pts:bid?took>=bid?bid*10+over:-bid*10:over};
}
function finish(S){
  S.phase='over';
  const r=[0,1].map(t=>{const x=pairResult(S.bids,S.tricks,t);S.bags[t]+=x.over;x.fine=0;while(S.bags[t]>=BAGS){S.bags[t]-=BAGS;x.fine-=100}x.sum=x.pts+x.nil+x.fine;S.score[t]+=x.sum;return x});
  S.hist.push(r.map(x=>x.sum));
  const end=Math.max(...S.score)>=S.target||Math.min(...S.score)<=FLOOR;
  S.result={r,win:end&&S.score[0]!==S.score[1]?S.score[0]>S.score[1]?0:1:-1}; // an equal score means one more hand
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
// how many tricks a hand is worth, card by card
function worth(h){
  const by=[0,1,2,3].map(s=>h.filter(c=>suit(c)===s).map(rank)),T=by[TR],n=T.length;let v=0;
  const has=r=>T.includes(r);
  if(has(12))v+=1;if(has(11))v+=n>1?.95:.6;if(has(10))v+=n>2?.75:.25;if(has(9))v+=n>3?.5:.1;v+=Math.max(0,n-4)*.8+(n===4?.15:0);
  let ruff=Math.min(n,3)-T.filter(r=>r>9).length;
  for(const s of[0,1,3]){
    const q=by[s],l=q.length,a=q.includes(12),k=q.includes(11),d=q.includes(10);
    if(a)v+=l>6?.6:.92;if(k)v+=l<2?.2:l>5?.35:a?.85:.62;if(d)v+=l<3?.08:a||k?.4:.22;
    if(l<3&&ruff>0){v+=[.85,.5,.15][l];ruff--}
  }
  return v;
}
// the chance that a hand can go through without a trick; only rough
function nilRisk(h){
  let risk=0;
  for(const s of[0,1,2,3]){const q=h.filter(c=>suit(c)===s).map(rank).sort((a,b)=>a-b);if(s===TR){if(q.some(r=>r>10)||q.length>3)return 9;q.forEach((r,i)=>risk+=Math.max(0,r-3-i)*.13)}else q.slice(0,3).forEach((r,i)=>risk+=Math.max(0,r-3-i*2.3)*.085)}
  return risk;
}
function chooseBid(S,level){
  const p=S.turn,h=S.hands[p],q=(p+2)%4,mate=S.bids[q],t=p%2;let v=worth(h);
  if(level==='easy')return Math.max(1,Math.round(v+(Math.random()-.5)*1.6));
  const risk=nilRisk(h),need=S.score[1-t]-S.score[t]>150?.15:0;
  if(mate!==0&&v<2.2&&risk<(mate>=4?.95:.62)+need)return 0;
  const others=S.bids.reduce((a,b)=>a+(b||0),0),left=S.bids.filter(b=>b==null).length;
  if(left===1&&others+v>13)v=Math.max(1,13-others); // there are only 13 tricks
  return Math.max(1,Math.min(13,Math.floor(v+(level==='hard'?.62:.55))));
}
const nilAlive=(S,p)=>S.bids[p]===0&&!S.tricks[p];
function quick(S){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const h=S.hands[p],gone=S.gone||(S.gone=new Set(S.seen)),mate=(p+2)%4,t=p%2,low=a=>a.reduce((x,c)=>rank(c)+(suit(c)===TR?13:0)<rank(x)+(suit(x)===TR?13:0)?c:x),high=a=>a.reduce((x,c)=>rank(c)>rank(x)?c:x);
  const top=c=>{for(let x=c+1;x<suit(c)*13+13;x++)if(!gone.has(x)&&!h.includes(x))return false;return true};
  const b=S.trick.length?best(S):null,wins=b?L.filter(c=>beats(c,b.c)):L,loses=b?L.filter(c=>!beats(c,b.c)):[];
  const last=S.trick.length===3,need=S.bids[t]+S.bids[t+2]-S.tricks[t]-S.tricks[t+2],foe=S.bids[1-t]+S.bids[3-t]-S.tricks[1-t]-S.tricks[3-t],left=h.length;
  if(nilAlive(S,p)){if(!b)return low(L);return loses.length?loses.reduce((x,c)=>rank(c)+(suit(c)===TR?20:0)>rank(x)+(suit(x)===TR?20:0)?c:x):low(wins)}
  const cover=nilAlive(S,mate),hunt=nilAlive(S,(p+1)%4)||nilAlive(S,(p+3)%4),want=need>0||foe>0&&foe>=left-1;
  if(!b){
    if(cover){const a=L.filter(top);return a.length?high(a):high(L)}
    if(hunt)return low(L);
    if(want){const a=L.filter(c=>suit(c)!==TR&&top(c));if(a.length)return a.reduce((x,c)=>h.filter(y=>suit(y)===suit(c)).length<h.filter(y=>suit(y)===suit(x)).length?c:x);const s=L.filter(c=>suit(c)===TR&&top(c));if(s.length&&h.filter(c=>suit(c)===TR).length>2)return s[0]}
    return low(L);
  }
  if(cover&&b.p===mate)return wins.length?last?low(wins):high(wins.filter(c=>suit(c)===suit(wins[0]))):low(L);
  if(!want&&!cover)return loses.length?high(loses.filter(c=>suit(c)!==TR).length?loses.filter(c=>suit(c)!==TR):loses):last?high(wins):low(wins);
  if(!wins.length)return low(L);
  const ours=b.p===mate;
  if(ours&&(last||top(b.c)&&suit(b.c)===suit(S.trick[0].c)))return loses.length?low(loses):low(L);
  if(last)return low(wins);
  const sure=wins.filter(top);if(suit(wins[0])===suit(S.trick[0].c)){if(sure.length)return low(sure);if(S.trick.length===1)return loses.length?low(loses):low(L);return ours&&rank(b.c)>8?low(L):high(wins)}
  return ours&&rank(b.c)>9?(loses.length?low(loses):low(L)):low(wins);
}
// deal the cards p cannot see at random, respecting what the others have shown
function imagine(S,p){
  const un=[];for(let c=0;c<52;c++)if(!S.seen.includes(c)&&!S.hands[p].includes(c))un.push(c);
  for(let go=0;;go++){
    const h=S.hands.map((x,i)=>i===p?[...x]:[]),need=S.hands.map((x,i)=>i===p?0:x.length);
    const can=c=>[0,1,2,3].filter(i=>i!==p&&need[i]>0&&(go>30||!S.voids[i][suit(c)]&&!(go<12&&S.bids[i]===0&&c>=TR*13+11&&c<TR*13+13))),open=[0,1,2,3].map(s=>can(s*13).length);let ok=true;
    for(const c of mix([...un]).sort((a,b)=>open[suit(a)]-open[suit(b)])){
      const o=can(c);if(!o.length){ok=false;break}
      let r=Math.random()*o.reduce((a,i)=>a+need[i],0),to=o[0];for(const i of o)if((r-=need[i])<0){to=i;break}
      h[to].push(c);need[to]--;
    }
    if(ok)return{...S,hands:h,gone:null};
  }
}
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),trick:[...T.trick],seen:[...T.seen],tricks:[...T.tricks],voids:T.voids.map(v=>[...v]),score:[0,0],bags:[0,0],hist:[],gone:null});
// play an imagined hand to its end and count what it brings the pair of p
function playOut(T,p){
  T.gone=new Set(T.seen);
  while(T.phase==='play'){if(T.won>=0)collect(T);else{const c=quick(T);play(T,c);T.gone.add(c)}}
  const v=t=>{const x=pairResult(T.bids,T.tricks,t);return x.pts+x.nil-x.over*7};return v(p%2)-v(1-p%2);
}
const DEALS={easy:0,normal:8,hard:30};
function chooseCard(S,level){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const n=DEALS[level]??8;
  if(!n)return Math.random()<.2?L[Math.random()*L.length|0]:quick({...S,gone:null});
  const sum=L.map(()=>0),first=quick({...S,gone:null});
  for(let k=0;k<n;k++){const T=imagine(S,p);L.forEach((c,i)=>{const U=copy(T);play(U,c);sum[i]+=playOut(U,p)})}
  sum[L.indexOf(first)]+=n*2; // between equals, the natural card
  return L[sum.indexOf(Math.max(...sum))];
}
function autoMove(S,level){if(S.phase==='bid')bid(S,chooseBid(S,level));else if(S.phase==='play'&&S.won<0)play(S,chooseCard(S,level))}
return{use:f=>{shuffleDeck=f},NAMES:['Mira','Otto','Nora','Leo'],newGame,nextHand,bid,play,collect,autoMove};
})();
/* ---------- Whist ---------- */
const WHIST=(()=>{
/* Whist with exact bids: rules and computer players. A card is a number 0-51: suit = c/13|0, rank = c%13.
   Suits: 0 clubs, 1 diamonds, 2 spades, 3 hearts. Ranks, low to high: two … ten, jack, queen, king, ace.
   Four players, each for themselves, with the 32 cards from seven up. A game is 24 hands, or 8 in the quick game. */
const suit=c=>c/13|0,rank=c=>c%13;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const DECK=[...Array(52).keys()].filter(c=>rank(c)>4);
const sizes=n=>n===8?[1,2,3,4,5,6,7,8]:[1,1,1,1,2,3,4,5,6,7,8,8,8,8,7,6,5,4,3,2,1,1,1,1]; // cards in each hand
const sortHand=(h,tr)=>{const at=[0,1,3,2].filter(s=>s!==tr).concat(tr<0?[]:[tr]);return h.sort((a,b)=>at.indexOf(suit(a))-at.indexOf(suit(b))||a-b)}; // trumps at the right end

const newGame=o=>deal({target:o&&o.target===8?8:24,score:[0,0,0,0],hist:[],hand:0,dealer:Math.random()*4|0});
function deal(S){
  const d=shuffleDeck([...DECK]);S.size=sizes(S.target)[S.hand++];S.dealer=(S.dealer+1)%4;
  const h=[0,1,2,3].map(()=>d.splice(0,S.size));S.up=d.length?d[0]:-1;S.tr=S.up<0?-1:suit(S.up); // all cards dealt: no trumps
  S.hands=h.map(x=>sortHand(x,S.tr));
  return Object.assign(S,{phase:'bid',turn:(S.dealer+1)%4,bids:[null,null,null,null],tricks:[0,0,0,0],trick:[],won:-1,count:0,seen:[],voids:[0,1,2,3].map(()=>[0,0,0,0]),last:null,lastBy:-1,result:null});
}
const nextHand=S=>deal(S);
// the dealer bids last and may not make the bids add up to the number of tricks; -1: every bid is open
function barred(S){
  if(S.phase!=='bid'||S.turn!==S.dealer)return -1;
  const x=S.size-S.bids.reduce((a,b)=>a+(b||0),0);return x<0?-1:x;
}
function bid(S,n){
  if(S.phase!=='bid'||!Number.isInteger(n)||n<0||n>S.size||n===barred(S))return false;
  S.bids[S.turn]=n;S.turn=(S.turn+1)%4;if(S.bids.every(x=>x!=null))S.phase='play';return true;
}
// follow suit; without the suit a trump has to be played; without a trump any card will do
function legal(S,p){
  const h=S.hands[p];if(!S.trick.length)return h;
  const same=h.filter(c=>suit(c)===suit(S.trick[0].c));if(same.length)return same;
  const t=h.filter(c=>suit(c)===S.tr);return t.length?t:h;
}
const beats=(a,b,tr)=>suit(a)===suit(b)?a>b:suit(a)===tr; // a is played after b
function best(S){let b=S.trick[0];for(const x of S.trick)if(x!==b&&beats(x.c,b.c,S.tr))b=x;return b}
function play(S,c){
  const p=S.turn;if(S.phase!=='play'||S.won>=0||!legal(S,p).includes(c))return false;
  if(S.trick.length){const s=suit(S.trick[0].c);if(suit(c)!==s){S.voids[p][s]=1;if(S.tr>=0&&suit(c)!==S.tr)S.voids[p][S.tr]=1}}
  S.hands[p]=S.hands[p].filter(x=>x!==c);S.trick.push({p,c});S.seen.push(c);
  if(S.trick.length===4)S.won=best(S).p;else S.turn=(p+1)%4;return true;
}
function collect(S){
  const w=S.won;if(w<0)return;
  S.tricks[w]++;S.last=S.trick;S.lastBy=w;S.trick=[];S.won=-1;S.turn=w;S.count++;
  if(!S.hands[w].length)finish(S);
}
const points=(b,t)=>b===t?5+b:-Math.abs(b-t);
function finish(S){
  S.phase='over';const got=S.bids.map((b,i)=>points(b,S.tricks[i]));
  S.score=S.score.map((x,i)=>x+got[i]);S.hist.push(got);
  S.result={got,win:S.hand>=S.target?S.score.indexOf(Math.max(...S.score)):-1}; // several players may share the best score
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
function quick(S){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const h=S.hands[p],tr=S.tr,v=c=>rank(c)+(suit(c)===tr?13:0),low=a=>a.reduce((x,c)=>v(c)<v(x)?c:x),high=a=>a.reduce((x,c)=>v(c)>v(x)?c:x);
  const out=c=>S.gone?S.gone.has(c):S.seen.includes(c),top=c=>{for(let x=c+1;x<suit(c)*13+13;x++)if(x!==S.up&&!out(x)&&!h.includes(x))return false;return true};
  const need=S.bids[p]-S.tricks[p];
  if(!S.trick.length){if(need>0){const a=L.filter(top);return a.length?high(a):need>=h.length?high(L):low(L)}return low(L)}
  const b=best(S),wins=L.filter(c=>beats(c,b.c,tr)),loses=L.filter(c=>!beats(c,b.c,tr)),last=S.trick.length===3;
  if(need<=0)return loses.length?high(loses):last?high(wins):low(wins);
  if(!wins.length)return low(L);
  if(last)return low(wins);
  const sure=wins.filter(c=>suit(c)===tr||top(c));return sure.length?low(sure):need>=h.length?high(wins):loses.length&&h.length>need+1?low(loses):high(wins);
}
// deal the cards p cannot see at random, respecting what the others have shown
function imagine(S,p){
  const un=DECK.filter(c=>c!==S.up&&!S.seen.includes(c)&&!S.hands[p].includes(c));
  for(let go=0;;go++){
    const h=S.hands.map((x,i)=>i===p?[...x]:[]),need=S.hands.map((x,i)=>i===p?0:x.length);let left=need.reduce((a,b)=>a+b,0),spare=un.length-left,ok=true;
    const can=c=>[0,1,2,3].filter(i=>need[i]>0&&(go>30||!S.voids[i][suit(c)])),open=[0,1,2,3].map(s=>can(s*13).length);
    for(const c of mix([...un]).sort((a,b)=>open[suit(a)]-open[suit(b)])){
      const o=can(c),n=o.reduce((a,i)=>a+need[i],0);
      if(!o.length||spare>0&&Math.random()*(n+spare)<spare){if(spare<=0){ok=false;break}spare--;continue} // this card was not dealt
      let r=Math.random()*n,to=o[0];for(const i of o)if((r-=need[i])<0){to=i;break}
      h[to].push(c);need[to]--;left--;
    }
    if(ok&&!left)return{...S,hands:h,gone:null};
  }
}
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),trick:[...T.trick],seen:[...T.seen],bids:[...T.bids],tricks:[...T.tricks],voids:T.voids.map(v=>[...v]),score:[0,0,0,0],hist:[],gone:null});
function playOut(T){
  T.gone=new Set(T.seen);
  while(T.phase==='play'){if(T.won>=0)collect(T);else{const c=quick(T);play(T,c);T.gone.add(c)}}
  return T;
}
// a first guess at the tricks in a hand
function worth(h,tr,size){
  let v=0;const n=h.filter(c=>suit(c)===tr).length;
  for(const c of h){const r=rank(c),l=h.filter(x=>suit(x)===suit(c)).length;
    if(suit(c)===tr)v+=size<3?[.5,.6,.7,.8,.85,.9,.95,1][r-5]:[.3,.35,.4,.5,.6,.75,.9,1][r-5]+(n>3?.2:0);
    else v+=size<3?[0,0,.02,.05,.1,.15,.25,.4][r-5]:r===12?.8:r===11?(l>1?.5:.3):r===10?(l>2?.25:.1):0}
  return v;
}
const DEALS={easy:0,normal:10,hard:40};
function chooseBid(S,level){
  const p=S.turn,h=S.hands[p],no=barred(S),n=DEALS[level]??10,all=[...Array(S.size+1).keys()].filter(b=>b!==no);let sum;
  if(!n){const v=worth(h,S.tr,S.size)+(Math.random()-.5)*1.4;return all.reduce((a,b)=>Math.abs(b-v)<Math.abs(a-v)?b:a)}
  // try the bids around the guess in imagined hands and keep the one that pays best
  const g=worth(h,S.tr,S.size),near=all.filter(b=>Math.abs(b-g)<2.1),list=near.length?near:all;sum=list.map(()=>0);
  for(let k=0;k<n;k++){
    const T=imagine(S,p);
    list.forEach((b,i)=>{const U=copy(T);U.bids=U.bids.map((x,q)=>q===p?b:x==null?Math.round(worth(T.hands[q],S.tr,S.size)):x);U.phase='play';U.turn=(S.dealer+1)%4;playOut(U);sum[i]+=points(b,U.tricks[p])});
  }
  return list[sum.indexOf(Math.max(...sum))];
}
function chooseCard(S,level){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const n=DEALS[level]??10;
  if(!n)return Math.random()<.2?L[Math.random()*L.length|0]:quick({...S,gone:null});
  const sum=L.map(()=>0),first=quick({...S,gone:null});
  for(let k=0;k<n;k++){const T=imagine(S,p);L.forEach((c,i)=>{const U=copy(T);play(U,c);playOut(U);U.bids.forEach((b,q)=>{sum[i]+=points(b,U.tricks[q])*(q===p?1:-.12)})})}
  sum[L.indexOf(first)]+=n*.2; // between equals, the natural card
  return L[sum.indexOf(Math.max(...sum))];
}
function autoMove(S,level){if(S.phase==='bid')bid(S,chooseBid(S,level));else if(S.phase==='play'&&S.won<0)play(S,chooseCard(S,level))}
return{use:f=>{shuffleDeck=f},NAMES:['Mira','Otto','Nora','Leo'],newGame,nextHand,bid,play,collect,autoMove};
})();
const COUNTING=9000;        // Cribbage: how long each counted hand stays on the table, unless everybody is ready sooner
const HOLD=3200;            // how long a finished trick (Cruce) or a roll that cannot be played (Backgammon) stays on the table
shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=crypto.getRandomValues(new Uint32Array(1))[0]%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
REMI.use(shuffle);CRUCE.use(shuffle);DOMI.use(shuffle);HEARTS.use(shuffle);CRIBB.use(shuffle);SEPT.use(shuffle);SPADE.use(shuffle);WHIST.use(shuffle);
CHECK.use(()=>crypto.getRandomValues(new Uint32Array(1))[0]/2**32);
// fair dice: numbers that would make some sides more likely are thrown away
BACK.use(()=>{for(;;){const x=crypto.getRandomValues(new Uint8Array(1))[0];if(x<252)return 1+x%6}});

const okKey=k=>typeof k==='string'&&/^[a-z0-9]{16,40}$/.test(k);
const okGame=g=>['remi','cruce','dominoes','backgammon','hearts','cribbage','septica','checkers','spades','whist'].includes(g)?g:'classic';
const okMode=m=>m==='block'?m:'draw';
// Dominoes: the version; Backgammon: the points a match goes to; Checkers: how far kings move
const kindFor=(g,m)=>g==='backgammon'?([3,5].includes(m)?m:1):g==='checkers'?(m==='fly'?m:'short'):okMode(m);
const pair=g=>['dominoes','backgammon','cribbage','checkers'].includes(g); // always two players
const own=g=>g==='cruce'||g==='hearts'||g==='septica'||g==='spades'||g==='whist'||pair(g); // games with fixed seats, where free seats belong to the computer
const okTimer=t=>[30,45,60].includes(t)?t:30;
// seconds for the move that is due. After a missed turn nobody has to wait longer than 30 seconds for the same person
const limit=st=>{const p=st.players[st.cur],c=st.cr;return!st.lobby&&p&&p.strikes&&!(c&&(c.phase==='pass'||c.phase==='discard'))?Math.min(st.timer,30):st.timer};
const okDiff=d=>['easy','normal','hard'].includes(d)?d:'normal';
const cleanName=n=>String(n??'').replace(/[^\p{L}\p{N} .'_-]/gu,'').replace(/\s+/g,' ').trim().slice(0,16);
const okTiles=a=>Array.isArray(a)&&a.length<=106&&a.every(x=>Number.isInteger(x)&&x>=0&&x<TILES.length);
const isAuto=p=>p.bot||p.away;
const person=(key,name='')=>({key,name,bot:false,score:0,rack:[],melded:false});
function addBot(players,game){
  const name=(game==='cruce'?CRUCE.NAMES:game==='dominoes'?DOMI.NAMES:game==='backgammon'?BACK.NAMES:game==='hearts'?HEARTS.NAMES:game==='cribbage'?CRIBB.NAMES:game==='septica'?SEPT.NAMES:game==='checkers'?CHECK.NAMES:game==='spades'?SPADE.NAMES:game==='whist'?WHIST.NAMES:game==='remi'?REMI.NAMES:BOTS).find(n=>!players.some(p=>p.bot&&p.name===n))||'Computer';
  return{key:null,name,bot:true,score:0,rack:[],melded:false};
}
const newRoom=o=>({lobby:true,round:0,turnId:0,table:[],pool:[],cur:0,over:null,recent:[],log:[],timer:30,diff:'normal',emptyAt:Date.now(),...o});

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

// Plays a whole Remi turn from what the page sent: take k tiles from the row (0 = already drawn), the steps, the discard.
// A step is {n:[tiles]} for a new set or {s:set,i:tile,l:left end} for adding to a set that lay there before.
// Works on a copy, so a refused turn changes nothing. Returns the new state, or the reason it was refused
function remiTurn(st0,m){
  const no='That move was not valid.',st=REMI.clone(st0),p=st.players[st.cur],num=x=>Number.isInteger(x);
  REMI.back(st);
  if(m.take!=null){if(!num(m.take)||m.take<0||m.take>=st.row.length)return no;const why=REMI.noTake(st,m.take);if(why)return why;REMI.takeTile(st,m.take)}
  if(!Array.isArray(m.steps)||m.steps.length>60||!num(m.d))return no;
  const b=REMI.base(st),drop=i=>{const k=p.rack.indexOf(i);if(k<0)return false;p.rack.splice(k,1);return true};
  for(const x of m.steps){
    if(!x||typeof x!=='object')return no;
    if(Array.isArray(x.n)){
      if(!okTiles(x.n)||x.n.length<3||!x.n.every(drop))return no;
      if(!REMI.read(x.n).ok)return'Every set you lay down must be a valid run or group.';
      st.table.push([...x.n]);
    }else{
      if(!num(x.s)||!num(x.i)||x.s<0||x.s>=b||!p.melded||!okTiles([x.i]))return no;
      const a=REMI.addTo(st.table[x.s],x.i,!!x.l);if(!a||!drop(x.i))return no;
      st.table[x.s]=a.set;if(a.out!=null)p.rack.push(a.out);
    }
  }
  const why=REMI.problem(st);if(why)return why;
  if(!p.rack.includes(m.d))return no;
  p.strikes=0;REMI.discard(st,m.d);return st;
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
    while(o.quick&&players.length<o.seats)players.push(addBot(players,o.game));
    const game=okGame(o.game),seats=pair(game)?2:o.seats||4,mode=kindFor(game,o.mode);
    if(own(game))while(players.length<seats)players.push(addBot(players,game));
    this.st=newRoom({game,seats,target:game==='backgammon'?mode:game==='dominoes'?100:game==='hearts'?(o.quick?50:100):game==='cribbage'?(o.quick?61:121):game==='septica'?(o.quick?2:3):game==='spades'?(o.quick?250:500):game==='whist'?(o.quick?8:24):o.quick?6:11,mode,players,quick:!!o.quick,startBy:o.quick?Date.now()+5000:0});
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
    if(own(st.game))return this.cardView(seat,here);
    const remi=st.game==='remi';
    return{t:'st',you:seat,now:Date.now(),quick:st.quick,s:{
      ...(remi?{row:st.row||[],phase:st.phase,take:null,up:st.up??null,atu:!!st.atu}:{}),
      lobby:st.lobby,round:st.round,turnId:st.turnId,turnStart:st.turnStart,table:st.table,pool:st.pool.length,cur:st.cur,over:st.over,
      recent:st.recent,log:st.log,last:st.last,timer:limit(st),diff:st.diff,host:'p'+st.players.findIndex(p=>!p.bot),
      start:{table:st.start?st.start.table:[],rack:st.start&&st.cur===seat?st.start.rack:[],...(remi&&st.start?{row:st.start.row,phase:st.start.phase}:{})},
      players:st.players.map((p,i)=>({uid:'p'+i,name:p.name,bot:p.bot,score:p.score,melded:p.melded,away:!!p.away,strikes:p.strikes||0,awayCount:p.awayCount||0,...(remi?{bonus:!!p.bonus,laid:p.laid||0}:{}),
        off:!p.bot&&!here.has(p.key),rack:i===seat?p.rack:p.rack.length}))}};
  }
  cardView(seat,here){ // only your own cards or tiles, and only the number of all others. Backgammon and Checkers hide nothing
    const st=this.st,c=st.cr,key=st.game==='dominoes'?'dm':st.game==='backgammon'?'bg':st.game==='hearts'?'ht':st.game==='cribbage'?'cb':st.game==='checkers'?'ck':st.game==='spades'?'sd':st.game==='whist'?'wh':'cr';
    return{t:'st',you:seat,now:Date.now(),quick:st.quick,s:{lobby:st.lobby,turnId:st.turnId,turnStart:st.turnStart,timer:limit(st),diff:st.diff,seats:st.seats,target:st.target,beat:!!st.beat,mode:st.mode,ready:st.ready||[],
      host:st.players.findIndex(p=>!p.bot),players:st.players.map(p=>({name:p.name,bot:p.bot,away:!!p.away,off:!p.bot&&!here.has(p.key)})),
      [key]:c?key==='bg'||key==='ck'?c:key==='sd'||key==='wh'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length)}:key==='cb'?this.cribView(c,seat):key==='ht'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),sent:c.sent.map((x,i)=>i===seat?x:x&&true),gave:c.gave.map((x,i)=>i===seat?x:null),got:c.got.map((x,i)=>i===seat?x:null)}:{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),stock:c.stock.length}:null}};
  }
  // Cribbage: the crib and the other hand stay hidden until they are counted
  cribView(c,seat){const at=c.show?c.show.at:-1;return{...c,stock:c.stock.length,hands:c.hands.map((h,i)=>i===seat?h:h.length),crib:at>1?c.crib:c.crib.length,kept:c.kept.map((h,i)=>i===seat||!h||at>=(i===c.dealer?1:0)?h:h.length)}}
  // Hearts: everybody passes cards at the same time. The computer does so at once, for itself and for people who are away
  passAll(all){const st=this.st,c=st.cr;
    if(st.game==='cribbage'){if(c.phase!=='discard')return false;st.players.forEach((p,i)=>{if(c.phase==='discard'&&!c.sent[i]&&(all||isAuto(p)))CRIBB.discard(c,i,CRIBB.chooseDiscard(c,i,p.bot?st.diff:'normal'))});st.cur=c.turn;return c.phase!=='discard'}
    if(st.game!=='hearts'||c.phase!=='pass')return false;st.players.forEach((p,i)=>{if(c.phase==='pass'&&!c.sent[i]&&(all||isAuto(p)))HEARTS.pass(c,i,HEARTS.choosePass(c,i,p.bot?st.diff:'normal'))});st.cur=c.turn;return c.phase!=='pass'}
  cardStep(){const st=this.st,c=st.cr;this.passAll();st.ready=[];st.turnId++;st.turnStart=Date.now();const bg=st.game==='backgammon';st.cur=bg?BACK.actor(c):c.turn;st.over=c.phase==='over';if(st.game==='cribbage'){st.holdAt=c.phase==='show'?Date.now()+(this.env.FAST?1200:COUNTING):c.pause?Date.now()+(this.env.FAST?500:HOLD):0;return}st.holdAt=(bg?c.phase==='move'&&!BACK.steps(c).length:c.won>=0||c.phase==='passed')?Date.now()+HOLD:0}
  cardMove(p,level){const c=this.st.cr;
    if(this.st.game==='backgammon'){const i=BACK.actor(c);BACK.botAct(c,level);if(!level&&c.phase==='move'&&c.turn===i)BACK.botAct(c,'');return} // out of time: roll and move in one go
    if(this.st.game==='dominoes'){const i=c.turn;DOMI.autoMove(c,level||'normal');if(!level&&c.phase==='play'&&c.turn===i)DOMI.autoMove(c,'normal');return} // out of time: draw and play in one go
    if(this.st.game==='cribbage')return CRIBB.autoMove(c,level||'normal');
    if(this.st.game==='hearts')return HEARTS.autoMove(c,level||'normal');
    if(this.st.game==='checkers')return CHECK.autoMove(c,level||'normal');
    if(this.st.game==='septica')return SEPT.autoMove(c,level||'normal');
    if(this.st.game==='spades')return SPADE.autoMove(c,level||'normal');
    if(this.st.game==='whist')return WHIST.autoMove(c,level||'normal');
    if(c.phase==='bid')CRUCE.bid(c,level?CRUCE.chooseBid(c,level):0);else CRUCE.play(c,CRUCE.chooseCard(c,level||'normal'))}
  cardAlarm(now){
    const st=this.st,c=st.cr,p=st.players[st.cur];
    if(st.holdAt){
      if(now<st.holdAt-100)return this.save();
      st.game==='backgammon'?BACK.commit(c):st.game==='hearts'?HEARTS.collect(c):st.game==='septica'?SEPT.collect(c):st.game==='spades'?SPADE.collect(c):st.game==='whist'?WHIST.collect(c):st.game==='cribbage'?this.count(c):c.phase==='passed'?CRUCE.nextHand(c):CRUCE.collect(c);this.cardStep();return this.save();
    }
    const passing=st.game==='hearts'&&c.phase==='pass'||st.game==='cribbage'&&c.phase==='discard';
    if(passing&&this.passAll()){this.cardStep();return this.save()}
    if(!passing&&isAuto(p)){this.cardMove(p,st.diff);this.cardStep();return this.save()}
    if(now<st.turnStart+limit(st)*1000+GRACE-200)return this.save();
    if(passing){const late=c.sent.flatMap((x,i)=>x?[]:[i]);for(const i of late){const q=st.players[i];q.strikes=(q.strikes||0)+1;if(q.strikes>=2)q.away=true}this.passAll(true);this.cardStep();return this.save({seat:late,o:{late:true}})}
    // time is up: a pass or a sensible card. Twice in a row, and the computer plays until the player comes back
    const i=st.cur;p.strikes=(p.strikes||0)+1;if(p.strikes>=2)p.away=true;
    this.cardMove(p,'');this.cardStep();return this.save({seat:i,o:{late:true}});
  }
  count(c){CRIBB.autoMove(c);if(c.phase==='done')CRIBB.nextHand(c)} // the next hand to be counted, or the next deal
  async cardDeal(){
    const st=this.st,here=this.present(),c=st.cr;
    if(st.lobby)st.players.forEach((p,i)=>{if(!p.bot&&!here.has(p.key)&&!st.quick)st.players[i]=addBot(st.players,st.game)});
    if(!st.players.some(p=>!p.bot))return this.close();
    if(st.game==='backgammon'){if(!c||c.result&&c.result.win>=0)st.cr=BACK.newGame({target:st.target});else BACK.nextHand(c)}
    else if(st.game==='dominoes'){if(!c||c.result&&c.result.win>=0)st.cr=DOMI.newGame({mode:st.mode,target:st.target});else DOMI.nextHand(c)}
    else if(st.game==='hearts'){if(!c||c.result&&c.result.win>=0)st.cr=HEARTS.newGame({target:st.target});else HEARTS.nextHand(c)}
    else if(st.game==='septica'){if(!c||c.result&&c.result.win>=0)st.cr=SEPT.newGame({n:st.seats,target:st.target});else SEPT.nextHand(c)}
    else if(st.game==='spades'){if(!c||c.result&&c.result.win>=0)st.cr=SPADE.newGame({target:st.target});else SPADE.nextHand(c)}
    else if(st.game==='whist'){if(!c||c.result&&c.result.win>=0)st.cr=WHIST.newGame({target:st.target});else WHIST.nextHand(c)}
    else if(st.game==='checkers'){if(!c)st.cr=CHECK.newGame({fly:st.mode==='fly'});else CHECK.nextHand(c)}
    else if(st.game==='cribbage'){if(!c||c.result)st.cr=CRIBB.newGame({target:st.target})}
    else if(!c||c.result&&c.result.win>=0)st.cr=CRUCE.newGame({n:st.seats,target:st.target,beat:st.beat});else CRUCE.nextHand(c);
    st.lobby=false;st.players.forEach(p=>{p.strikes=0;p.away=p.gone=!p.bot&&!here.has(p.key)});
    this.cardStep();return this.save();
  }
  // saves, shows everyone the new state, and sets the clock for whatever happens next
  async save(extra){
    const st=this.st,here=this.present();
    const anyone=st.players.some(p=>!p.bot&&here.has(p.key));
    // who lost the connection, and since when. Whoever was replaced for that reason gets the seat back on returning
    st.players.forEach((p,i)=>{if(p.bot)return;if(!here.has(p.key)){p.goneAt=p.goneAt||Date.now();return}p.goneAt=0;if(p.gone){p.gone=false;if(p.away){p.away=false;p.strikes=0;if(st.cur===i&&!st.holdAt)st.turnStart=Date.now()}}});
    if(anyone){if(st.emptyAt){st.emptyAt=0;if(!st.lobby&&!st.over)st.turnStart=Date.now()}}else if(!st.emptyAt)st.emptyAt=Date.now();
    let due=0;
    if(st.quick&&st.lobby)due=st.startBy;
    else if(!anyone)due=st.emptyAt+EMPTY;
    else if(own(st.game)&&st.holdAt)due=st.holdAt;
    else if(!st.lobby&&!st.over)due=isAuto(st.players[st.cur])?this.think():st.turnStart+limit(st)*1000+GRACE;
    if(anyone&&!st.lobby&&!st.over)for(const p of st.players)if(!p.bot&&!p.away&&p.goneAt)due=Math.min(due,p.goneAt+GONE);
    await this.ctx.storage.put('st',st);
    if(due)await this.ctx.storage.setAlarm(Math.max(due,Date.now()+50));else await this.ctx.storage.deleteAlarm();
    for(const ws of this.ctx.getWebSockets()){
      const k=this.keyOf(ws),seat=k?st.players.findIndex(p=>p.key===k):-1;
      if(seat>=0)this.send(ws,{...this.view(seat,here),...(extra&&[].concat(extra.seat).includes(seat)?extra.o:{}),...(extra&&extra.all&&extra.not!==seat?{say:extra.all}:{})});
    }
  }
  // the computer takes its time: 20 to 30 seconds in the tile rummy games, where there is a table to study, and a moment in the others
  think(){
    const st=this.st,p=st.players[st.cur],now=Date.now();
    if(this.env.FAST||st.hurry===st.turnId)return now+500+Math.random()*300;
    if(own(st.game)||!p.bot)return now+2000+Math.random()*1000;
    return Math.max(now+500,st.turnStart+20e3+st.turnId*7919%1e4);
  }
  async close(){
    for(const ws of this.ctx.getWebSockets())try{ws.close(4004,'closed')}catch(e){}
    this.st=null;await this.ctx.storage.deleteAlarm();await this.ctx.storage.deleteAll();
  }
  async deal(){ // before the first round, people who are not here are replaced; later the computer plays for them until they return
    if(own(this.st.game))return this.cardDeal();
    const st=this.st,here=this.present();
    st.players=st.players.filter(p=>p.bot||here.has(p.key)||st.quick||st.round);
    if(!st.round)st.players.forEach((p,i)=>{if(!p.bot&&!here.has(p.key)){st.players[i]={...addBot(st.players,st.game),score:p.score}}});
    if(!st.players.some(p=>!p.bot))return this.close();
    st.game==='remi'?REMI.deal(st):dealState(st);
    st.players.forEach(p=>{if(!p.bot&&!here.has(p.key))p.away=p.gone=true});
    await this.save();
  }
  async alarm(){
    const st=this.st;if(!st)return;
    const here=this.present(),now=Date.now();
    if(st.quick&&st.lobby)return this.deal();
    if(!st.players.some(p=>!p.bot&&here.has(p.key))){if(st.emptyAt&&now-st.emptyAt>=EMPTY-1000)return this.close();return this.save()}
    if(st.lobby||st.over)return;
    const lost=st.players.filter(p=>!p.bot&&!p.away&&!here.has(p.key)&&p.goneAt&&now-p.goneAt>=GONE-200);
    if(lost.length){for(const p of lost)p.away=p.gone=true;if((st.game==='hearts'||st.game==='cribbage')&&st.cr&&this.passAll())this.cardStep();return this.save()}
    if(own(st.game))return this.cardAlarm(now);
    const i=st.cur,p=st.players[i];
    if(isAuto(p)){st.game==='remi'?REMI.botTurn(st):botStep(st);return this.save()}
    if(now<st.turnStart+limit(st)*1000+GRACE-200)return this.save();
    if(st.game==='remi'){REMI.timeUp(st);return this.save({seat:i,o:{late:true}})}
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
    if(own(st.game)){
      const dom=st.game==='dominoes',bg=st.game==='backgammon',ht=st.game==='hearts',cb=st.game==='cribbage',sp=st.game==='septica',ck=st.game==='checkers',wh=st.game==='whist',sd=st.game==='spades'||wh,c=st.cr,no=why=>this.send(ws,{...this.view(i,this.present()),no:why});
      if(dom&&(m.t==='tile'||m.t==='draw'||m.t==='pass')){
        if(!mine)return no('late');
        if(m.t==='tile'?!Number.isInteger(m.c)||!DOMI.play(c,m.c,m.end):m.t==='draw'?!DOMI.draw(c):!DOMI.pass(c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(bg&&['roll','double','take','drop','move'].includes(m.t)){
        if(!mine||st.holdAt)return no('late');
        if(!(m.t==='roll'?BACK.roll(c):m.t==='double'?BACK.offer(c):m.t==='move'?BACK.playTurn(c,m.m):BACK.answer(c,m.t==='take')))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(ht&&['pass','card','moon'].includes(m.t)){
        if(m.t==='pass'){ // not a turn: everyone who has not passed yet may do so
          if(st.lobby||st.over||p.away||m.turnId!==st.turnId||c.phase!=='pass')return no('late');
          if(!HEARTS.pass(c,i,m.cards))return no('bad');
          p.strikes=0;st.cur=c.turn;if(c.phase!=='pass')this.cardStep();return this.save();
        }
        if(!mine||st.holdAt)return no('late');
        if(m.t==='card'?!Number.isInteger(m.c)||!HEARTS.play(c,m.c):!HEARTS.moon(c,m.add))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(cb&&['crib','card','go','ok'].includes(m.t)){
        if(m.t==='crib'){ // both players choose at the same time
          if(st.lobby||st.over||p.away||m.turnId!==st.turnId||c.phase!=='discard')return no('late');
          if(!CRIBB.discard(c,i,m.cards))return no('bad');
          p.strikes=0;st.cur=c.turn;if(c.phase!=='discard')this.cardStep();return this.save();
        }
        if(m.t==='ok'){ // has seen the counting. It goes on when everybody has
          if(st.lobby||st.over||c.phase!=='show'||m.turnId!==st.turnId)return;
          st.ready=[0,1].map(k=>k===i||!!(st.ready||[])[k]);const here=this.present();
          if(st.players.every((q,k)=>isAuto(q)||!here.has(q.key)||st.ready[k])){this.count(c);this.cardStep()}
          return this.save();
        }
        if(!mine||st.holdAt)return no('late');
        if(m.t==='card'?!Number.isInteger(m.c)||!CRIBB.play(c,m.c):!CRIBB.go(c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(ck&&m.t==='move'){
        if(!mine)return no('late');
        if(!Array.isArray(m.m)||m.m.length>13||!CHECK.play(c,m.m))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(sp&&(m.t==='card'||m.t==='stop')){
        if(!mine||st.holdAt)return no('late');
        if(m.t==='card'?!Number.isInteger(m.c)||!SEPT.play(c,m.c):!SEPT.stop(c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(sd&&(m.t==='bid'||m.t==='card')){
        if(!mine||st.holdAt)return no('late');
        const G=wh?WHIST:SPADE;if(m.t==='bid'?!G.bid(c,m.b):!Number.isInteger(m.c)||!G.play(c,m.c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(!dom&&!bg&&!ht&&!cb&&!sp&&!ck&&!sd&&(m.t==='bid'||m.t==='card')){
        if(!mine||st.holdAt)return no('late');
        if(m.t==='bid'?!Number.isInteger(m.b)||!CRUCE.bid(c,m.b):!Number.isInteger(m.c)||!CRUCE.play(c,m.c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(m.t==='back'&&p.away){p.away=false;p.strikes=0;if(st.cur===i&&!st.holdAt)st.turnStart=now;return this.save()}
      if(m.t==='next'&&st.over&&m.round===c.hand)return this.deal();
      if(!st.lobby||st.quick)return;
      if(m.t==='name'){p.name=cleanName(m.name);return this.save()}
      if(!host)return;
      if(m.t==='opt'){
        st.timer=okTimer(m.timer??st.timer);st.diff=okDiff(m.diff??st.diff);if(ck){if(m.mode!=null)st.mode=kindFor('checkers',m.mode);return this.save()}if((bg?[1,3,5]:dom?[50,100,150]:ht?[50,100]:cb?[61,121]:sp?[2,3,5]:wh?[8,24]:sd?[250,500]:[6,11,21]).includes(m.target))st.target=m.target;if(bg||ht||cb||sd)return this.save();if(dom){if(m.mode!=null)st.mode=okMode(m.mode);return this.save()}
        if(m.beat!=null)st.beat=!!m.beat;
        const folk=st.players.filter(p=>!p.bot);
        if((m.seats===2||m.seats===4)&&m.seats!==st.seats&&folk.length<=m.seats){
          st.seats=m.seats;if(m.seats===2)st.players=folk;else if(folk.length===2)st.players=[folk[0],addBot(folk,st.game),folk[1]];
          while(st.players.length<m.seats)st.players.push(addBot(st.players,st.game));
        }
        return this.save();
      }
      if(m.t==='swap'&&!dom&&!bg&&!ht&&!cb&&!ck&&st.seats===4){st.players.splice(1,0,st.players.pop());return this.save()} // the other three move one seat on
      if(m.t==='start')return this.deal();
      return;
    }
    // someone who is alone with the computer need not wait for it
    if(m.t==='skip'){if(!st.lobby&&!st.over&&m.turnId===st.turnId&&isAuto(st.players[st.cur])&&!st.players.some((q,k)=>k!==i&&!q.bot&&!q.away&&this.present().has(q.key))){st.hurry=st.turnId;return this.save()}return}
    if(st.game==='remi'){
      const late='Your time ran out before the move arrived.',refuse=no=>this.send(ws,{...this.view(i,this.present()),no});
      if(m.t==='draw'){if(!mine)return refuse(late);if(st.phase!=='draw')return refuse('You already have your tile for this turn.');const d=REMI.drawTile(st);return this.save({seat:i,o:{drew:d}})}
      if(m.t==='play'){if(!mine)return refuse(late);const r=remiTurn(st,m);if(typeof r==='string')return refuse(r);this.st=r;return this.save()}
      if(m.t==='live')return;
    }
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
    if(m.t==='opt'){st.timer=okTimer(m.timer??st.timer);st.diff=okDiff(m.diff??st.diff);if(st.game==='remi'&&m.atu!=null)st.atu=!!m.atu;return this.save()}
    if(m.t==='addbot'&&st.players.length<4){st.players.push(addBot(st.players,st.game));return this.save()}
    if(m.t==='rmbot'&&st.players[m.i]?.bot){st.players.splice(m.i,1);return this.save()}
    if(m.t==='start'){
      const here=this.present();
      if(st.players.filter(p=>p.bot||here.has(p.key)).length>=2)return this.deal();
    }
  }
  async hello(ws,m){
    const st=this.st;if(!okKey(m.key)||this.keyOf(ws))return;
    if(okGame(m.game)!==okGame(st.game)){this.send(ws,{t:'other',game:okGame(st.game)});return ws.close(4004,'other game')}
    if(!st.players.some(p=>p.key===m.key)){
      if(st.quick||!st.lobby){this.send(ws,{t:'gone',why:'That game has already started.'});return ws.close(4004,'started')}
      if(own(st.game)){ // the first one sits down, the next one opposite; in Cruce that is a partner
        const at=(st.players.every(p=>p.bot)?[0]:[2,1,3,0]).find(x=>st.players[x]&&st.players[x].bot);
        if(at==null){this.send(ws,{t:'gone',why:'That room is full.'});return ws.close(4004,'full')}
        st.players[at]=person(m.key,cleanName(m.name));
      }else if(st.players.length>=4){this.send(ws,{t:'gone',why:'That room is full.'});return ws.close(4004,'full')}
      else st.players.push(person(m.key,cleanName(m.name)));
    }
    for(const o of this.ctx.getWebSockets())if(o!==ws&&this.keyOf(o)===m.key){o.serializeAttachment({});try{o.close(4001,'elsewhere')}catch(e){}}
    ws.serializeAttachment({key:m.key});
    if(st.quick&&st.lobby){const here=this.present();if(st.players.every(p=>p.bot||here.has(p.key)))return this.deal()}
    return this.save();
  }
  async leave(ws,i){
    const st=this.st,who=st.players[i].name||'Player '+(i+1);
    ws.serializeAttachment({});try{ws.close(4000,'bye')}catch(e){}
    const was=st.players[i].name;
    if(st.lobby&&!st.quick&&!own(st.game))st.players.splice(i,1);
    else{const b=addBot(st.players,st.game);Object.assign(st.players[i],{key:null,bot:true,away:false,name:b.name})}
    if(!st.players.some(p=>!p.bot))return this.close();
    if(!st.lobby&&st.cr&&(st.game==='hearts'||st.game==='cribbage')&&this.passAll())this.cardStep();
    if(own(st.game))return this.save({all:st.lobby?'':{left:was,seat:i,as:st.players[i].name}});
    return this.save({all:st.lobby?'':`${who} left, so the computer takes over as ${st.players[i].name}.`});
  }
  async webSocketClose(ws){this.rate.delete(ws);const k=this.keyOf(ws);ws.serializeAttachment({});try{ws.close()}catch(e){}if(k&&this.st)await this.save()}
  async webSocketError(ws){return this.webSocketClose(ws)}
}

/* ---------- quick match: groups people who press the button within a few seconds of each other ---------- */
// the games people can vote for on the home page. Only the counts are kept, never who voted
const POLL=['solitaire','spades','reversi','morris','checkers']; // Checkers and Spades have been built; pages opened earlier may still send them
export class Lobby extends DurableObject{
  queues={};
  lately=[];
  async votes(game){
    const v=await this.ctx.storage.get('votes')||{};if(!game)return v;
    const now=Date.now();this.lately=this.lately.filter(t=>now-t<6e4);if(this.lately.length>=60)return null; // a flood of votes is not from people
    this.lately.push(now);v[game]=(v[game]||0)+1;await this.ctx.storage.put('votes',v);return v;
  }
  // someone canceled or closed the page
  leave(key,tag){for(const id in this.queues){const q=this.queues[id],k=q.wait.findIndex(w=>w.key===key&&w.tag===tag);if(k<0)continue;q.wait.splice(k,1)[0].done(null);if(!q.wait.length)clearTimeout(q.timer)}}
  async find(key,seats,game,mode,tag){
    const id=okGame(game)+seats+(pair(okGame(game))?kindFor(game,mode):''),q=this.queues[id]||(this.queues[id]={wait:[],timer:0,seats,game:okGame(game),mode:kindFor(game,mode)});
    const twin=q.wait.findIndex(w=>w.key===key);if(twin>=0)q.wait.splice(twin,1)[0].done(null);
    return new Promise(done=>{
      q.wait.push({key,done,tag});
      if(q.wait.length>=seats)this.seat(id);
      else if(q.wait.length===1){clearTimeout(q.timer);q.timer=setTimeout(()=>this.seat(id),this.env.FAST?4000:WAIT)}
    });
  }
  async seat(id){
    const q=this.queues[id],{seats,game,mode}=q,group=q.wait.splice(0,seats);clearTimeout(q.timer);
    if(group.length<2)return group.forEach(w=>w.done(null)); // nobody else: the player's own page starts a computer game
    let code=null;try{code=await openRoom(this.env,{quick:true,game,mode,seats,keys:group.map(w=>w.key)})}catch(e){}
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
    const lobby=()=>env.LOBBY.get(env.LOBBY.idFromName('main'));
    if(url.pathname==='/api/vote'&&req.method==='GET')return say(await lobby().votes()); // the result, for anyone who opens the address
    const from=req.headers.get('origin');
    if(!from||new URL(from).host!==url.host)return say({error:'not allowed'},403);
    const room=url.pathname.match(/^\/api\/room\/([A-Z]{4})$/);
    if(room&&req.headers.get('upgrade')==='websocket')return env.ROOMS.get(env.ROOMS.idFromName(room[1])).fetch(req);
    if(req.method==='POST'&&url.pathname==='/api/room'){let b={};try{b=await req.json()}catch(e){}return say({code:await openRoom(env,{game:okGame(b&&b.game),mode:b&&b.mode})})}
    if(req.method==='POST'&&url.pathname==='/api/vote'){let b={};try{b=await req.json()}catch(e){}if(!POLL.includes(b&&b.game))return say({error:'bad request'},400);return await lobby().votes(b.game)?say({ok:true}):say({error:'too many'},429)}
    if(req.method==='POST'&&url.pathname==='/api/match'){
      let b={};try{b=await req.json()}catch(e){}
      if(okKey(b.key)&&typeof b.leave==='string'){await env.LOBBY.get(env.LOBBY.idFromName('main')).leave(b.key,b.leave);return say({ok:true})}
      if(!okKey(b.key)||![2,3,4].includes(b.seats)||['cruce','septica'].includes(okGame(b.game))&&b.seats===3||['hearts','spades','whist'].includes(okGame(b.game))&&b.seats!==4||pair(okGame(b.game))&&b.seats!==2)return say({error:'bad request'},400);
      return say({code:await env.LOBBY.get(env.LOBBY.idFromName('main'))
        .find(b.key,b.seats,b.game,b.mode,typeof b.tag==='string'?b.tag.slice(0,16):'')});
    }
    return say({error:'not found'},404);
  }
};
