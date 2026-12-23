// Fuxi Games server for Cloudflare: serves the website and runs online games of Tessera, Cruce, Dominoes, Backgammon, Hearts, Cribbage, Șeptică, Checkers, Spades, Whist, Canasta, Macao, Tabinet, Rentz, Reversi, Nine Men's Morris, Five in a Row, Gin Rummy and Nu te supăra, frate!
// Made by build-site.py from online/server.js and the rules in index.html (Classic), remi/rules.js (Remi), cruce/rules.js (Cruce), dominoes/rules.js (Dominoes), backgammon/rules.js (Backgammon), hearts/rules.js (Hearts), cribbage/rules.js (Cribbage), septica/rules.js (Șeptică), checkers/rules.js (Checkers), spades/rules.js (Spades), whist/rules.js (Whist), canasta/rules.js (Canasta), macao/rules.js (Macao), tabinet/rules.js (Tabinet), rentz/rules.js (Rentz), reversi/rules.js (Reversi), morris/rules.js (Nine Men's Morris) five-in-a-row/rules.js with fiverow/game.js (Five in a Row) gin-rummy/rules.js with ginrummy/game.js (Gin Rummy) and nu-te-supara/rules.js with ntsgame/game.js (Nu te supăra, frate!). Edit those, not the built copy.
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
/* ---------- Rentz ---------- */
const RENTZ=(()=>{
/* Rentz: rules and computer players. A card is a number 0-51: suit = c/13|0, rank = c%13.
   Suits: 0 clubs, 1 diamonds, 2 spades, 3 hearts. Ranks, low to high: two … ten, jack, queen, king, ace.
   Four players, each for themselves, with the 32 cards from seven up. Every hand is one of seven small games.
   In the full game everybody chooses each of the seven once (28 hands), in the quick game each is played once (7 hands). */
const suit=c=>c/13|0,rank=c=>c%13;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const DECK=[...Array(52).keys()].filter(c=>rank(c)>4);
const KING=0,QUEENS=1,DIAMONDS=2,TRICKS=3,TEN=4,ALL=5,LAYOUT=6; // the seven games
const HK=50,CT=8,JACK=9,PLACE=[400,300,200,100]; // king of hearts, ten of clubs, the rank that opens a suit, points for getting rid of the cards
const sortHand=h=>{const at=[0,1,2,3];return h.sort((a,b)=>at.indexOf(suit(a))-at.indexOf(suit(b))||a-b)};

const newGame=o=>deal({target:o&&o.target===28?28:7,score:[0,0,0,0],hist:[],hand:0,dealer:Math.random()*4|0,used:[0,1,2,3].map(()=>Array(7).fill(0))});
const openKinds=S=>[0,1,2,3,4,5,6].filter(k=>!S.used[S.dealer][k]); // what this dealer can still choose
function deal(S){
  const d=shuffleDeck([...DECK]);S.hand++;S.dealer=(S.dealer+1)%4;
  Object.assign(S,{hands:[0,1,2,3].map(i=>sortHand(d.slice(i*8,i*8+8))),phase:'pick',kind:-1,turn:S.dealer,got:[0,0,0,0],trick:[],won:-1,count:0,seen:[],lack:[[],[],[],[]],last:null,lastBy:-1,lay:[null,null,null,null],skip:[],out:[],result:null});
  if(S.target===7)begin(S,S.hand-1);else if(openKinds(S).length===1)begin(S,openKinds(S)[0]); // nothing to choose
  return S;
}
const nextHand=S=>deal(S);
function begin(S,k){
  S.kind=k;if(S.target!==7)S.used[S.dealer][k]=1;S.phase='play';S.turn=S.dealer;
  if(k===LAYOUT&&!legal(S,S.turn).length)pass(S);
}
function pick(S,k){if(S.phase!=='pick'||!openKinds(S).includes(k))return false;begin(S,k);return true}
const fits=(S,c)=>{const l=S.lay[suit(c)],r=rank(c);return l?r===l[0]-1||r===l[1]+1:r===JACK};
// the six trick games: follow suit if you can. The layout: a jack, or the next card at one of the ends
function legal(S,p){
  const h=S.hands[p];if(S.kind===LAYOUT)return h.filter(c=>fits(S,c));
  if(!S.trick.length)return h;
  const same=h.filter(c=>suit(c)===suit(S.trick[0].c));return same.length?same:h;
}
function best(S){let b=S.trick[0];for(const x of S.trick)if(suit(x.c)===suit(b.c)&&x.c>b.c)b=x;return b}
// points in one card, and in a whole trick
const cost=(k,c)=>k===KING?c===HK?-100:0:k===QUEENS?rank(c)===10?-30:0:k===DIAMONDS?suit(c)===1?-20:0:k===TEN?c===CT?100:0:k===ALL?cost(KING,c)+cost(QUEENS,c)+cost(DIAMONDS,c):0;
const value=(k,t)=>t.reduce((a,x)=>a+cost(k,x.c),k===TRICKS||k===ALL?-20:0);
// the next player who still has cards and can play one. The players in between pass
function pass(S){
  S.skip=S.skip||[];
  for(let n=0;n<8;n++){
    const p=S.turn;if(S.hands[p].length){if(S.hands[p][0]<0||legal(S,p).length)return; // online the browser cannot see the other hands: the server tells who passes
      S.skip.push(p);
      for(const c of DECK)if(!S.seen.includes(c)&&fits(S,c)&&!S.lack[p].includes(c))S.lack[p].push(c)} // everyone can see what this player does not have
    S.turn=(p+1)%4;
  }
}
function play(S,c){
  const p=S.turn;if(S.phase!=='play'||S.won>=0||!legal(S,p).includes(c))return false;
  if(S.kind===LAYOUT){
    const s=suit(c),r=rank(c),l=S.lay[s];S.hands[p]=S.hands[p].filter(x=>x!==c);S.lay[s]=l?[Math.min(l[0],r),Math.max(l[1],r)]:[r,r];S.seen.push(c);S.lastBy=p;S.skip=[];S.count++;
    if(!S.hands[p].length){S.got[p]=PLACE[S.out.length];S.out.push(p);if(S.out.length===3){const q=S.hands.findIndex(h=>h.length);S.got[q]=PLACE[3];S.out.push(q);finish(S);return true}}
    S.turn=(p+1)%4;pass(S);return true;
  }
  if(S.trick.length){const s=suit(S.trick[0].c);if(suit(c)!==s)for(let x=s*13+5;x<s*13+13;x++)if(!S.lack[p].includes(x))S.lack[p].push(x)}
  S.hands[p]=S.hands[p].filter(x=>x!==c);S.trick.push({p,c});S.seen.push(c);
  if(S.trick.length===4)S.won=best(S).p;else S.turn=(p+1)%4;return true;
}
// a hand also ends when the cards it is about have all been taken
const spent=S=>{const n=f=>S.seen.filter(f).length;return S.kind===KING?S.seen.includes(HK):S.kind===TEN?S.seen.includes(CT):S.kind===QUEENS?n(c=>rank(c)===10)===4:S.kind===DIAMONDS?n(c=>suit(c)===1)===8:false};
function collect(S){
  const w=S.won;if(w<0)return;
  S.got[w]+=value(S.kind,S.trick);S.last=S.trick;S.lastBy=w;S.trick=[];S.won=-1;S.turn=w;S.count++;
  if(!S.hands[w].length||spent(S))finish(S);
}
function finish(S){
  S.phase='over';S.score=S.score.map((x,i)=>x+S.got[i]);S.hist.push({k:S.kind,got:[...S.got]});
  S.result={got:[...S.got],win:S.hand>=S.target?S.score.indexOf(Math.max(...S.score)):-1}; // several players may share the best score
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
const pickBy=(a,f)=>a.reduce((x,c)=>f(c)>f(x)?c:x);
function quick(S){
  const p=S.turn,L=legal(S,p),h=S.hands[p],k=S.kind;if(L.length===1)return L[0];
  if(k===LAYOUT){ // first the cards that open a way for my other cards, last the ones that only help the others
    return pickBy(L,c=>{let v=0;const r=rank(c),s=suit(c);for(const x of h)if(suit(x)===s&&x!==c&&(r===JACK||(r>JACK?x>c:x<c)))v+=2+Math.abs(rank(x)-r);
      for(let x=s*13+5;x<s*13+13;x++)if(x!==c&&!S.seen.includes(x)&&!h.includes(x)&&(r===JACK||(r>JACK?x>c:x<c)))v-=1;return v});
  }
  const want=k===TEN,w=c=>-cost(k,c);
  if(!S.trick.length){
    if(want)return h.includes(CT)?pickBy(L,c=>suit(c)===0?c===CT?-9:0:-rank(c)):pickBy(L,c=>suit(c)===0?rank(c)>8?20+rank(c):5:rank(c)/9);
    const higher=c=>{let n=0;for(let x=c+1;x<suit(c)*13+13;x++)if(!S.seen.includes(x)&&!h.includes(x))n++;return n};
    return pickBy(L,c=>higher(c)-(higher(c)?0:6)-w(c)/25);
  }
  const b=best(S).c,led=suit(S.trick[0].c),last=S.trick.length===3,v=value(k,S.trick);
  if(suit(L[0])!==led)return want?pickBy(L,c=>(c===CT?-50:0)-rank(c)+(suit(c)===0&&rank(c)>8?-8:0)):pickBy(L,c=>w(c)*2+rank(c)+(k===KING&&suit(c)===3&&rank(c)===12?9:0)+(k===QUEENS&&rank(c)>10?4:0));
  const wins=L.filter(c=>c>b),loses=L.filter(c=>c<b);
  if(want){const good=S.trick.some(x=>x.c===CT);
    if(good&&wins.length)return last?wins[0]:wins[wins.length-1];
    if(L.includes(CT)&&last&&b<CT)return CT;const rest=L.filter(c=>c!==CT);return pickBy(rest.length?rest:L,c=>led===0&&last?rank(c):-rank(c))}
  if(loses.length)return pickBy(loses,c=>w(c)*2+rank(c));
  if(last)return pickBy(wins,c=>-w(c)*2+rank(c)*(v===0||wins.length?1:0));
  return pickBy(wins,c=>-w(c)*2-rank(c));
}
// deal the cards p cannot see at random, respecting what the others have shown
function imagine(S,p){
  const un=DECK.filter(c=>!S.seen.includes(c)&&!S.hands[p].includes(c)),lack=S.lack.map(a=>new Set(a));
  for(let go=0;;go++){
    const h=S.hands.map((x,i)=>i===p?[...x]:[]),need=S.hands.map((x,i)=>i===p?0:x.length),can=c=>[0,1,2,3].filter(i=>need[i]>0&&(go>40||!lack[i].has(c)));
    const hard=new Map(un.map(c=>[c,can(c).length]));let ok=true;
    for(const c of mix([...un]).sort((a,b)=>hard.get(a)-hard.get(b))){
      const o=can(c),n=o.reduce((a,i)=>a+need[i],0);if(!o.length){ok=false;break}
      let r=Math.random()*n,to=o[0];for(const i of o)if((r-=need[i])<0){to=i;break}
      h[to].push(c);need[to]--;
    }
    if(ok)return{...S,hands:h.map(x=>x.sort((a,b)=>a-b))};
  }
}
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),trick:[...T.trick],seen:[...T.seen],got:[...T.got],lay:T.lay.map(l=>l&&[...l]),out:[...T.out],skip:[],lack:[[],[],[],[]],score:[0,0,0,0],hist:[],used:T.used.map(u=>[...u])});
function playOut(T){while(T.phase==='play'){if(T.won>=0)collect(T);else play(T,quick(T))}return T}
const DEALS={easy:0,normal:8,hard:40},MEAN=[-25,-30,-40,-40,25,-135,250]; // what each game brings on average
const gain=(U,p)=>U.got[p]*1.2-U.got.reduce((a,b)=>a+b,0)*.2;
function chooseKind(S,level){
  const o=openKinds(S),n=DEALS[level]??8,p=S.turn;if(!n||o.length<2)return o[Math.random()*o.length|0];
  const sum=o.map(()=>0);for(let i=0;i<n;i++){const T=imagine(S,p);o.forEach((k,j)=>{const U=copy(T);begin(U,k);playOut(U);sum[j]+=U.got[p]-MEAN[k]})}
  return o[sum.indexOf(Math.max(...sum))];
}
function chooseCard(S,level){
  const p=S.turn,L=legal(S,p);if(L.length===1)return L[0];
  const n=DEALS[level]??8;if(!n)return Math.random()<.25?L[Math.random()*L.length|0]:quick(S);
  const sum=L.map(()=>0),first=quick(S);
  for(let i=0;i<n;i++){const T=imagine(S,p);L.forEach((c,j)=>{const U=copy(T);play(U,c);playOut(U);sum[j]+=gain(U,p)})}
  sum[L.indexOf(first)]+=n; // between equals, the natural card
  return L[sum.indexOf(Math.max(...sum))];
}
function autoMove(S,level){if(S.phase==='pick')pick(S,chooseKind(S,level));else if(S.phase==='play'&&S.won<0)play(S,chooseCard(S,level))}
return{use:f=>{shuffleDeck=f},NAMES:['Mira','Otto','Nora','Leo'],newGame,nextHand,pick,play,collect,autoMove};
})();
/* ---------- Canasta ---------- */
const CANA=(()=>{
/* Canasta rules engine + computer players for Fuxi Games.
   Pure logic, no DOM: works in the browser (global `Canasta`) and in Node.
   Card ids 0-103 are two standard decks (id % 52, suit = id/13, rank = id%13
   with 0=Two .. 12=Ace, suits Clubs/Diamonds/Spades/Hearts as in cards.js);
   ids 104-107 are the four jokers.
   Every action leaves S.ev, which says what happened; tell(S.ev, names) puts it into words.
   Seats: 0 You, 1 Otto, 2 Mira (your partner), 3 Nora. Team = seat % 2. */
const Canasta = (() => {
  'use strict';
  const NAMES = ['You', 'Otto', 'Mira', 'Nora'];
  const TARGET = 5000;
  const RANK_NAMES = { 4: 'Fours', 5: 'Fives', 6: 'Sixes', 7: 'Sevens', 8: 'Eights', 9: 'Nines', 10: 'Tens', 11: 'Jacks', 12: 'Queens', 13: 'Kings', 14: 'Aces' };
  const RANK_ONE = { 2: 'Two', 3: 'Three', 4: 'Four', 5: 'Five', 6: 'Six', 7: 'Seven', 8: 'Eight', 9: 'Nine', 10: 'Ten', 11: 'Jack', 12: 'Queen', 13: 'King', 14: 'Ace' };
  const SUITS = ['Clubs', 'Diamonds', 'Spades', 'Hearts'];

  const isJoker = id => id >= 104;
  const rank = id => isJoker(id) ? 0 : (id % 52) % 13 + 2;        // 2..14, joker 0
  const suit = id => isJoker(id) ? -1 : Math.floor((id % 52) / 13);
  const isWild = id => isJoker(id) || rank(id) === 2;
  const isRed3 = id => rank(id) === 3 && (suit(id) === 1 || suit(id) === 3);
  const isBlack3 = id => rank(id) === 3 && (suit(id) === 0 || suit(id) === 2);
  const isNatural = id => !isWild(id) && rank(id) >= 4;
  function cardValue(id) {
    if (isJoker(id)) return 50;
    const r = rank(id);
    if (r === 14 || r === 2) return 20;
    if (r >= 8) return 10;
    if (r >= 4) return 5;
    if (r === 3) return isBlack3(id) ? 5 : 0; // red threes score as a bonus, not card value
    return 0;
  }
  const cardName = id => isJoker(id) ? 'Joker' : RANK_ONE[rank(id)] + ' of ' + SUITS[suit(id)];
  const teamOf = seat => seat % 2;
  // what happened, in whole sentences: names[0] is the person reading it
  function tell(e, names) {
    if (!e) return '';
    if (e.k === 'empty') return 'The stock is empty — the hand ends.';
    const me = e.p === 0, who = me ? 'You' : (names || NAMES)[e.p], out = e.out ? ' ' + who + ' went out!' : '';
    if (e.k === 'stuck') return who + ' cannot move — the hand ends.';
    if (e.k === 'draw') return who + ' drew from the stock.' + (e.reds ? ' A red three was set aside for the bonus.' : '');
    if (e.k === 'take') return who + ' took the discard pile (' + e.n + (e.n === 1 ? ' card' : ' cards') + ') and melded the ' + cardName(e.c) + '.' + out;
    if (e.k === 'meld') return who + ' melded ' + RANK_NAMES[e.r].toLowerCase() + ' (' + e.n + ' cards).' + (e.can ? ' That is a canasta!' : '') + out;
    return who + ' discarded the ' + cardName(e.c) + '.' + (isWild(e.c) ? ' The pile is frozen.' : '') + out + (e.end ? ' The hand ends.' : '');
  }
  const done = (S, ev, more) => { S.ev = ev; return Object.assign({ ok: true, msg: tell(ev) }, more); };
  const sumValues = ids => ids.reduce((a, id) => a + cardValue(id), 0);

  function initialRequirement(matchScore) {
    if (matchScore < 0) return 15;
    if (matchScore < 1500) return 50;
    if (matchScore < 3000) return 90;
    return 120;
  }

  function sortHand(hand) {
    const key = id => isJoker(id) ? -2 : rank(id) === 2 ? -1 : rank(id);
    return hand.sort((a, b) => key(b) - key(a) || suit(a) - suit(b) || a - b);
  }

  function shuffle(a, rng) {
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  }

  function newMatch(rng) {
    const S = {
      match: [0, 0], handNo: 0, dealer: 3, target: TARGET,
      stock: [], pile: [], frozen: false, hands: [[], [], [], []],
      melds: [{}, {}], reds: [[], []], initialDone: [false, false],
      turn: 0, phase: 'draw', turns: 0, wentOut: -1, lastScore: null,
      initialThisTurn: 0, drewThisTurn: false
    };
    newHand(S, rng || Math.random);
    return S;
  }

  function drawReplacement(S, seat) {
    // Draw one non-red-three card into the hand, setting red threes aside.
    // Returns the card drawn, or null if the stock ran out.
    while (S.stock.length) {
      const c = S.stock.pop();
      if (isRed3(c)) { S.reds[teamOf(seat)].push(c); continue; }
      S.hands[seat].push(c);
      return c;
    }
    return null;
  }

  function newHand(S, rng) {
    rng = rng || Math.random;
    S.handNo++;
    S.dealer = (S.dealer + 1) % 4;
    const deck = shuffle(Array.from({ length: 108 }, (_, i) => i), rng);
    S.stock = deck;
    S.pile = []; S.frozen = false;
    S.hands = [[], [], [], []];
    S.melds = [{}, {}]; S.reds = [[], []];
    S.initialDone = [false, false];
    S.wentOut = -1; S.turns = 0; S.initialThisTurn = 0; S.drewThisTurn = false;
    S.ev = null; S.back = null; S.melded = 0;
    for (let k = 0; k < 11; k++)
      for (let s = 0; s < 4; s++) S.hands[(S.dealer + 1 + s) % 4].push(S.stock.pop());
    // Red threes dealt are set aside for the bonus and replaced.
    for (let s = 0; s < 4; s++) {
      let guard = 0;
      while (S.hands[s].some(isRed3) && guard++ < 20) {
        const i = S.hands[s].findIndex(isRed3);
        S.reds[teamOf(s)].push(S.hands[s].splice(i, 1)[0]);
        drawReplacement(S, s);
      }
      sortHand(S.hands[s]);
    }
    // Upcard starts the discard pile. A red three goes to the bottom of the
    // stock and we flip again; a wild card freezes the pile from the start.
    let up = S.stock.pop();
    let guard = 0;
    while (isRed3(up) && guard++ < 8) { S.stock.unshift(up); up = S.stock.pop(); }
    S.pile = [up];
    S.frozen = isWild(up);
    S.turn = (S.dealer + 1) % 4;
    S.phase = 'draw';
    return S;
  }

  const meldRanks = (S, team) => Object.keys(S.melds[team]).map(Number).sort((a, b) => b - a);
  const hasCanasta = (S, team) => meldRanks(S, team).some(r => S.melds[team][r].length >= 7);
  const teamMelded = (S, team) => meldRanks(S, team).length > 0;

  /* Validate a set of cards as a meld (new, or added to an existing meld of
     targetRank). Returns {ok, rank, value, reason}. */
  function validateMeld(S, team, ids, targetRank) {
    if (!ids || ids.length === 0) return { ok: false, reason: 'Select cards to meld.' };
    if (new Set(ids).size !== ids.length) return { ok: false, reason: 'Duplicate cards.' };
    if (ids.some(isRed3)) return { ok: false, reason: 'Red threes are never melded — they score as a bonus.' };
    if (ids.some(isBlack3)) return { ok: false, reason: 'Black threes cannot be melded in this game. Discard one to block the pile.' };
    const naturals = ids.filter(isNatural);
    const wilds = ids.filter(isWild);
    const existing = targetRank != null ? (S.melds[team][targetRank] || null) : null;
    if (naturals.length === 0) {
      if (!existing) return { ok: false, reason: 'A meld needs at least two natural cards of the same rank.' };
      const exNat = existing.filter(isNatural).length;
      const exWild = existing.filter(isWild).length;
      if (exWild + wilds.length > exNat)
        return { ok: false, reason: 'Wild cards may never outnumber the natural cards in a meld.' };
      return { ok: true, rank: targetRank, value: sumValues(ids) };
    }
    const r = rank(naturals[0]);
    if (naturals.some(id => rank(id) !== r))
      return { ok: false, reason: 'All natural cards in a meld must be the same rank.' };
    if (targetRank != null && targetRank !== r)
      return { ok: false, reason: 'Those cards do not match that meld.' };
    const meld = S.melds[team][r] || null;
    if (!meld) {
      if (naturals.length < 2) return { ok: false, reason: 'A new meld needs at least two natural cards of the same rank.' };
      if (ids.length < 3) return { ok: false, reason: 'A meld needs at least three cards.' };
      if (wilds.length > naturals.length)
        return { ok: false, reason: 'Wild cards may never outnumber the natural cards in a meld.' };
    } else {
      const exNat = meld.filter(isNatural).length;
      const exWild = meld.filter(isWild).length;
      if (exWild + wilds.length > exNat + naturals.length)
        return { ok: false, reason: 'Wild cards may never outnumber the natural cards in a meld.' };
    }
    return { ok: true, rank: r, value: sumValues(ids) };
  }

  function canTake(S, seat) {
    const team = teamOf(seat);
    const no = reason => ({ ok: false, reason });
    if (S.phase !== 'draw') return no('You have already drawn this turn.');
    if (S.pile.length === 0) return no('The discard pile is empty.');
    const top = S.pile[S.pile.length - 1];
    if (isBlack3(top)) return no('A black three on top blocks the pile.');
    if (isRed3(top)) return no('That pile cannot be taken.');
    if (isWild(top)) return no('A wild card on top freezes the pile — nobody can take it this turn.');
    const r = rank(top);
    const pair = S.hands[seat].filter(id => isNatural(id) && rank(id) === r).slice(0, 2);
    const hasPair = pair.length === 2;
    const hasMeld = !!S.melds[team][r];
    if (S.frozen && !hasPair)
      return no('The pile is frozen: you need a natural pair of ' + RANK_NAMES[r].toLowerCase() + ' in hand to take it.');
    if (!S.frozen && !hasPair && !hasMeld)
      return no('To take the pile, the top card must match a natural pair in your hand or a meld your team already has.');
    const forcedValue = cardValue(top) + (hasPair ? sumValues(pair) : 0);
    if (!S.initialDone[team] && forcedValue < initialRequirement(S.match[team]))
      return no('Your first meld must be worth at least ' + initialRequirement(S.match[team]) +
        ' points; taking the pile would only meld ' + forcedValue + '.');
    // after taking the pile there has to be a move: two cards (one is discarded), or a canasta to go out with
    const left = S.hands[seat].length + S.pile.slice(0, -1).filter(id => !isRed3(id)).length;
    const room = n => hasCanasta(S, team) || (S.melds[team][r] || []).length + 1 + n >= 7 || left - n >= 2;
    const use = hasPair && (room(2) || S.frozen || !hasMeld) ? pair : [];
    if (!room(use.length)) return no('Your team needs a canasta (a meld of seven) before you can go out.');
    return { ok: true, top, rank: r, pair: use, viaMeld: hasMeld, forcedValue };
  }

  const fail = reason => ({ ok: false, reason });

  function drawStock(S, seat) {
    if (S.phase !== 'draw' || S.turn !== seat) return fail('It is not your draw.');
    if (S.stock.length === 0) { endHand(S, -1); return done(S, { k: 'empty', p: seat }, { ended: true }); }
    const before = S.reds[teamOf(seat)].length;
    const c = drawReplacement(S, seat);
    // the last card was a red three: there is nothing left to replace it with, so the hand ends
    if (c == null) { endHand(S, -1); return done(S, { k: 'empty', p: seat }, { ended: true }); }
    sortHand(S.hands[seat]);
    S.phase = 'play'; S.drewThisTurn = true; S.initialThisTurn = 0;
    const reds = S.reds[teamOf(seat)].length - before;
    mark(S);
    return done(S, { k: 'draw', p: seat, reds }, { card: c });
  }

  function takePile(S, seat) {
    if (S.turn !== seat) return fail('It is not your turn.');
    const chk = canTake(S, seat);
    if (!chk.ok) return fail(chk.reason);
    const team = teamOf(seat);
    const pile = S.pile.slice();
    const top = pile.pop();
    // Meld the top card at once, with the natural pair if one was required/used.
    const meldCards = [top];
    if (chk.pair.length === 2) {
      for (const id of chk.pair) S.hands[seat].splice(S.hands[seat].indexOf(id), 1);
      meldCards.push(...chk.pair);
    }
    if (!S.melds[team][chk.rank]) S.melds[team][chk.rank] = [];
    S.melds[team][chk.rank].push(...meldCards);
    S.initialDone[team] = true;
    // The rest of the pile goes into the hand (any red threes score as bonus).
    for (const id of pile) {
      if (isRed3(id)) S.reds[team].push(id);
      else S.hands[seat].push(id);
    }
    S.pile = []; S.frozen = false;
    sortHand(S.hands[seat]);
    S.phase = 'play'; S.drewThisTurn = true; S.initialThisTurn = 0;
    const ev = { k: 'take', p: seat, n: pile.length + 1, c: top };
    if (!S.hands[seat].length) { ev.out = true; endHand(S, team); return done(S, ev, { ended: true }); }
    mark(S);
    return done(S, ev);
  }

  // the state right after drawing, so that the melds of this turn can be taken back
  function mark(S) {
    const t = teamOf(S.turn);
    S.back = JSON.stringify({ hand: S.hands[S.turn], melds: S.melds[t], initialDone: S.initialDone[t] }); S.melded = 0;
  }
  function undo(S, seat) {
    if (S.phase !== 'play' || S.turn !== seat || !S.melded || !S.back) return fail('It is not your turn.');
    const b = JSON.parse(S.back), t = teamOf(seat);
    S.hands[seat] = b.hand; S.melds[t] = b.melds; S.initialDone[t] = b.initialDone; S.initialThisTurn = 0; S.melded = 0;
    S.ev = { k: 'undo', p: seat };
    return { ok: true, msg: 'Melds undone. Meld again, or discard.' };
  }

  function meld(S, seat, ids, targetRank) {
    if (S.phase !== 'play' || S.turn !== seat) return fail('You can meld after drawing, on your turn.');
    const team = teamOf(seat);
    if (!ids.every(id => S.hands[seat].includes(id))) return fail('Those cards are not in your hand.');
    const v = validateMeld(S, team, ids, targetRank);
    if (!v.ok) return fail(v.reason);
    const remaining = S.hands[seat].length - ids.length;
    const meldAfter = (S.melds[team][v.rank] || []).length + ids.length;
    const canastaAfter = hasCanasta(S, team) || meldAfter >= 7;
    if (remaining === 0 && !canastaAfter)
      return fail('Your team needs a canasta (a meld of seven) before you can go out.');
    if (remaining === 1 && !canastaAfter && S.hands[seat].filter(id => !ids.includes(id)).length === 1) {
      // Allowed, but the player must keep a discard they can legally make;
      // discarding the last card without a canasta is rejected at discard time.
    }
    for (const id of ids) S.hands[seat].splice(S.hands[seat].indexOf(id), 1);
    if (!S.melds[team][v.rank]) S.melds[team][v.rank] = [];
    S.melds[team][v.rank].push(...ids);
    if (!S.initialDone[team]) {
      S.initialThisTurn += v.value;
      if (S.initialThisTurn >= initialRequirement(S.match[team])) S.initialDone[team] = true;
    }
    sortHand(S.hands[seat]);
    const madeCanasta = meldAfter >= 7 && meldAfter - ids.length < 7;
    S.melded = (S.melded || 0) + 1;
    const ev = { k: 'meld', p: seat, r: v.rank, n: S.melds[team][v.rank].length, can: madeCanasta };
    if (remaining === 0) { ev.out = true; endHand(S, team); return done(S, ev, { ended: true }); }
    return done(S, ev);
  }

  function discard(S, seat, id) {
    if (S.phase !== 'play' || S.turn !== seat) return fail('You can discard after drawing, on your turn.');
    const team = teamOf(seat);
    if (!S.hands[seat].includes(id)) return fail('That card is not in your hand.');
    if (!S.initialDone[team] && teamMelded(S, team) && S.initialThisTurn > 0)
      return fail('Your first melds this turn total ' + S.initialThisTurn + ' points; you need ' +
        initialRequirement(S.match[team]) + ' before you can discard. Meld more, or undo.');
    if (S.hands[seat].length === 1 && !hasCanasta(S, team))
      return fail('Your team needs a canasta before you can go out. Keep a card back, or undo a meld.');
    S.hands[seat].splice(S.hands[seat].indexOf(id), 1);
    S.pile.push(id);
    if (isWild(id)) S.frozen = true;
    S.turns++;
    const ev = { k: 'discard', p: seat, c: id }; S.back = null; S.melded = 0;
    if (S.hands[seat].length === 0) { ev.out = true; endHand(S, team); return done(S, ev, { ended: true }); }
    if (S.turns > 600) { ev.end = true; endHand(S, -1); return done(S, ev, { ended: true }); }
    S.turn = (seat + 1) % 4;
    S.phase = 'draw'; S.drewThisTurn = false; S.initialThisTurn = 0;
    return done(S, ev);
  }

  function endHandIfStuck(S, seat) {
    // Stock empty and the player does not / cannot take the pile.
    if (S.phase === 'draw' && S.turn === seat && S.stock.length === 0) {
      endHand(S, -1);
      return done(S, { k: 'empty', p: seat }, { ended: true });
    }
    return fail('The hand is not stuck.');
  }

  function scoreTeam(S, team, wentOutTeam) {
    const lines = [];
    let meldPoints = 0, canastaBonus = 0;
    for (const r of meldRanks(S, team)) {
      const cards = S.melds[team][r];
      meldPoints += sumValues(cards);
      if (cards.length >= 7) {
        const natural = cards.every(id => !isWild(id));
        canastaBonus += natural ? 500 : 300;
        lines.push({ label: (natural ? 'Natural canasta' : 'Mixed canasta') + ' (' + RANK_NAMES[r].toLowerCase() + ')', points: natural ? 500 : 300 });
      }
    }
    lines.unshift({ label: 'Cards melded', points: meldPoints });
    const redCount = S.reds[team].length;
    let redBonus = 0;
    if (redCount) {
      const base = redCount === 4 ? 800 : redCount * 100;
      redBonus = teamMelded(S, team) ? base : -base;
      lines.push({ label: 'Red threes × ' + redCount + (teamMelded(S, team) ? '' : ' (no meld — counts against you)'), points: redBonus });
    }
    let outBonus = 0;
    if (wentOutTeam === team) { outBonus = 100; lines.push({ label: 'Going out', points: 100 }); }
    let penalty = 0;
    for (const seat of [team, team + 2]) penalty += sumValues(S.hands[seat]);
    if (penalty) lines.push({ label: 'Cards left in hand', points: -penalty });
    const total = meldPoints + canastaBonus + redBonus + outBonus - penalty;
    return { lines, total, meldPoints, canastaBonus, redBonus, outBonus, penalty };
  }

  function endHand(S, wentOutTeam) {
    S.wentOut = wentOutTeam;
    const scores = [scoreTeam(S, 0, wentOutTeam), scoreTeam(S, 1, wentOutTeam)];
    S.match[0] += scores[0].total;
    S.match[1] += scores[1].total;
    S.lastScore = { handNo: S.handNo, wentOut: wentOutTeam, teams: scores, match: S.match.slice() };
    const done = (S.match[0] >= TARGET || S.match[1] >= TARGET) && S.match[0] !== S.match[1];
    S.phase = done ? 'matchOver' : 'handOver';
    return S.lastScore;
  }

  /* ---------------- computer players ---------------- */

  function handCounts(hand) {
    const m = new Map();
    for (const id of hand) if (isNatural(id)) {
      if (!m.has(rank(id))) m.set(rank(id), []);
      m.get(rank(id)).push(id);
    }
    return m;
  }

  // All melds the AI would like to make right now, best first.
  function plannedMelds(S, seat) {
    const team = teamOf(seat);
    const hand = S.hands[seat].slice();
    const counts = handCounts(hand);
    const wilds = hand.filter(isWild).sort((a, b) => cardValue(a) - cardValue(b)); // spend 2s before jokers
    const plans = [];
    const used = new Set();
    // 1. Add naturals to existing melds (completing a canasta first).
    const ranks = [...counts.keys()].sort((a, b) => {
      const ma = S.melds[team][a] ? S.melds[team][a].length : 0;
      const mb = S.melds[team][b] ? S.melds[team][b].length : 0;
      return mb - ma || b - a;
    });
    for (const r of ranks) {
      if (S.melds[team][r]) {
        const ids = counts.get(r).slice();
        plans.push({ ids, rank: r, value: sumValues(ids), why: 'add' });
        ids.forEach(id => used.add(id));
      }
    }
    // 2. New melds from three or more naturals.
    for (const r of ranks) {
      if (S.melds[team][r]) continue;
      const ids = counts.get(r).filter(id => !used.has(id));
      if (ids.length >= 3) {
        plans.push({ ids: ids.slice(), rank: r, value: sumValues(ids), why: 'new' });
        ids.forEach(id => used.add(id));
      }
    }
    // 3. Pairs completed with a wild card: only for the initial meld, a big
    //    hand, or high ranks — wild cards are precious.
    let wi = 0;
    for (const r of ranks) {
      if (S.melds[team][r]) continue;
      const ids = counts.get(r).filter(id => !used.has(id));
      if (ids.length === 2 && wi < wilds.length) {
        const want = !S.initialDone[team] || hand.length >= 14 || r >= 13;
        if (want) {
          const meldIds = [...ids, wilds[wi++]];
          plans.push({ ids: meldIds, rank: r, value: sumValues(meldIds), why: 'pair-wild' });
          meldIds.forEach(id => used.add(id));
        }
      }
    }
    // 4. A wild card to complete a canasta (meld of six), or to grow a meld
    //    of five when holding several wilds.
    for (const r of meldRanks(S, team)) {
      const size = S.melds[team][r].length +
        plans.filter(p => p.rank === r).reduce((a, p) => a + p.ids.length, 0);
      const exWild = S.melds[team][r].filter(isWild).length;
      const exNat = S.melds[team][r].filter(isNatural).length +
        plans.filter(p => p.rank === r).reduce((a, p) => a + p.ids.filter(isNatural).length, 0);
      if (wi < wilds.length && exWild + 1 <= exNat && (size === 6 || (size === 5 && wilds.length - wi >= 2))) {
        const id = wilds[wi++];
        plans.push({ ids: [id], rank: r, value: cardValue(id), why: 'wild-canasta' });
        used.add(id);
      }
    }
    return plans;
  }

  function aiDiscardChoice(S, seat) {
    const team = teamOf(seat), opp = 1 - team;
    const hand = S.hands[seat];
    const counts = handCounts(hand);
    let best = null, bestScore = -Infinity;
    for (const id of hand) {
      let sc = 0;
      if (isBlack3(id)) sc += 60;                       // blocks the pile, worth little
      else if (isWild(id)) sc -= 200;                   // almost never throw a wild
      else {
        const r = rank(id);
        const held = counts.get(r) ? counts.get(r).length : 0;
        if (held === 1) sc += 30;                       // singleton
        if (held === 2) sc -= 25;                       // keep pairs
        if (held >= 3) sc -= 60;                        // keep meld material
        if (S.melds[team][r]) sc -= 20;                 // partner may add to it / we can next turn
        if (S.melds[opp][r]) sc -= 45;                  // opponents could take the pile with it
        sc += (14 - r) * 1.5;                           // prefer shedding low cards
        sc -= cardValue(id) * 0.4;
      }
      if (sc > bestScore) { bestScore = sc; best = id; }
    }
    return best;
  }

  function aiWantsPile(S, seat) {
    const chk = canTake(S, seat);
    if (!chk.ok) return false;
    const team = teamOf(seat);
    const size = S.pile.length;
    if (S.stock.length === 0) {
      // With no stock, only take a pile that plausibly lets us go out.
      return hasCanasta(S, team) && size <= 3 && S.hands[seat].length <= 6;
    }
    const meldSize = S.melds[team][chk.rank] ? S.melds[team][chk.rank].length : 0;
    if (meldSize >= 6) return true;                     // completes / grows a canasta
    if (!S.initialDone[team]) return size >= 2;         // gets the first meld down
    if (size >= 5) return true;
    if (size >= 3 && chk.pair.length === 2) return true;
    if (size >= 2 && chk.viaMeld) return true;
    if (S.hands[seat].length <= 4 && size >= 2) return true;
    return false;
  }

  /* One AI action. Returns the action result (with .msg), or null if the
     hand/match is over. Safe to call for any seat; the UI uses it for the
     three computer seats and the simulation uses it for all four. */
  function aiStep(S) {
    if (S.phase === 'handOver' || S.phase === 'matchOver') return null;
    const seat = S.turn, team = teamOf(seat);
    if (S.phase === 'draw') {
      if (aiWantsPile(S, seat)) return takePile(S, seat);
      if (S.stock.length === 0) return endHandIfStuck(S, seat);
      return drawStock(S, seat);
    }
    // phase 'play': meld one group at a time, then discard.
    const plans = possible(S, seat, plannedMelds(S, seat));
    if (plans.length) {
      const totalPlanned = plans.reduce((a, p) => a + p.value, 0);
      const initialOk = S.initialDone[team] ||
        S.initialThisTurn + totalPlanned >= initialRequirement(S.match[team]);
      if (initialOk) {
        for (const p of plans) {
          const remaining = S.hands[seat].length - p.ids.length;
          const meldAfter = (S.melds[team][p.rank] || []).length + p.ids.length;
          const canastaAfter = hasCanasta(S, team) || meldAfter >= 7;
          if (remaining === 0 && !canastaAfter) continue;
          if (remaining === 1 && !canastaAfter) continue; // keep a legal discard
          const res = meld(S, seat, p.ids, p.rank);
          if (res.ok) return res;
        }
      }
    }
    // Discard. If the only card left cannot legally be discarded (no
    // canasta), the AI should not have melded down to it; as a safety net,
    // end the hand rather than loop forever.
    const id = aiDiscardChoice(S, seat);
    const res = discard(S, seat, id);
    if (!res.ok) {
      if (undo(S, seat).ok) { const again = discard(S, seat, aiDiscardChoice(S, seat)); if (again.ok) return again; }
      endHand(S, -1);
      return done(S, { k: 'stuck', p: seat }, { ended: true });
    }
    return res;
  }

  // the planned melds that can all be laid down and still leave a move
  function possible(S, seat, plans) {
    const team = teamOf(seat), size = {}; let left = S.hands[seat].length, can = hasCanasta(S, team); const ok = [];
    for (const p of plans) {
      const n = (size[p.rank] ?? (S.melds[team][p.rank] || []).length) + p.ids.length;
      if (left - p.ids.length < 2 && !can && n < 7) continue;
      size[p.rank] = n; left -= p.ids.length; can = can || n >= 7; ok.push(p);
    }
    return ok;
  }

  /* One step for the computer, also when it takes over in the middle of a turn. timeUp: the player ran out of
     time, so the turn is only finished: nothing is melded, and a card that is safe to lose is discarded. */
  function autoMove(S, timeUp) {
    if (S.phase !== 'draw' && S.phase !== 'play') return null;
    const seat = S.turn, team = teamOf(seat);
    // somebody's first meld that is not enough yet: it stays when the rest is in the hand, otherwise it is taken back
    if (S.phase === 'play' && !S.initialDone[team] && S.initialThisTurn > 0 && (timeUp || S.initialThisTurn +
      possible(S, seat, plannedMelds(S, seat)).reduce((a, p) => a + p.value, 0) < initialRequirement(S.match[team]))) undo(S, seat);
    if (!timeUp) return aiStep(S);
    if (S.phase === 'draw') { const r = drawStock(S, seat); if (r.ended) return r; }
    const r = discard(S, seat, aiDiscardChoice(S, seat));
    return r.ok ? r : aiStep(S);
  }

  function hint(S, seat) {
    const team = teamOf(seat);
    if (S.phase === 'draw') {
      if (aiWantsPile(S, seat)) {
        const chk = canTake(S, seat);
        return { type: 'take', cards: chk.pair, text: 'Take the pile: meld the ' + cardName(chk.top) +
          (chk.pair.length ? ' with your pair' : ' onto your meld') + ' and pick up ' + S.pile.length + ' cards.' };
      }
      return { type: 'draw', cards: [], text: 'Draw from the stock.' };
    }
    if (S.phase === 'play') {
      const plans = possible(S, seat, plannedMelds(S, seat));
      const totalPlanned = plans.reduce((a, p) => a + p.value, 0);
      if (plans.length && (S.initialDone[team] || S.initialThisTurn + totalPlanned >= initialRequirement(S.match[team]))) {
        const p = plans[0];
        return { type: 'meld', cards: p.ids.slice(), rank: p.rank, text: 'Meld your ' + RANK_NAMES[p.rank].toLowerCase() + '.' };
      }
      if (plans.length && !S.initialDone[team])
        return { type: 'discard', cards: [aiDiscardChoice(S, seat)], text: 'Your melds total ' + totalPlanned +
          ' points; your first meld needs ' + initialRequirement(S.match[team]) + '. Keep building and discard safely.' };
      const id = aiDiscardChoice(S, seat);
      return { type: 'discard', cards: [id], text: 'Discard the ' + cardName(id) + '.' +
        (isBlack3(id) ? ' A black three blocks the pile for the next player.' : '') };
    }
    return { type: 'none', cards: [], text: '' };
  }

  function allCardIds(S) {
    const ids = [...S.stock, ...S.pile];
    for (const h of S.hands) ids.push(...h);
    for (const t of [0, 1]) {
      ids.push(...S.reds[t]);
      for (const r of meldRanks(S, t)) ids.push(...S.melds[t][r]);
    }
    return ids;
  }

  return {
    NAMES, TARGET, RANK_NAMES, tell, undo, autoMove, rank, suit, isWild, isJoker, isRed3, isBlack3,
    isNatural, cardValue, cardName, teamOf, initialRequirement, sortHand,
    newMatch, newHand, meldRanks, hasCanasta, teamMelded, validateMeld,
    canTake, drawStock, takePile, meld, discard, endHandIfStuck, endHand,
    scoreTeam, aiStep, aiDiscardChoice, aiWantsPile, plannedMelds, hint, allCardIds
  };
})();

const rng=()=>crypto.getRandomValues(new Uint32Array(1))[0]/2**32;
return{...Canasta,NAMES:['Otto','Mira','Nora','Leo'],newMatch:()=>Canasta.newMatch(rng),newHand:S=>Canasta.newHand(S,rng)};
})();
/* ---------- Macao ---------- */
const MACAO=(()=>{
/* Macao: rules and computer players. A card is a number 0-51: suit = c/13|0, rank = c%13 (0 is the two, 12 the ace).
   Suits: 0 clubs, 1 diamonds, 2 spades, 3 hearts. Two to four players, each for themselves, five cards each.
   Two and three: the next player draws that many, or adds another two or three, or stops it with a four.
   Seven: fits on anything and names the suit. Ace: the next player misses a turn. */
const suit=c=>c/13|0,rank=c=>c%13,TWO=0,THREE=1,FOUR=2,SEVEN=5,ACE=12;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const sortHand=h=>h.sort((a,b)=>[0,1,3,2].indexOf(suit(a))-[0,1,3,2].indexOf(suit(b))||a-b);
const special=c=>[TWO,THREE,FOUR,SEVEN,ACE].includes(rank(c));
const cost=c=>rank(c)===ACE?11:rank(c)>8?10:rank(c)+2; // what a card left in hand is worth to the winner

const newGame=o=>{const n=o&&[2,3,4].includes(o.players)?o.players:4;return deal({n,target:o&&o.target||100,score:Array(n).fill(0),hist:[],hand:0,dealer:Math.random()*n|0})};
function deal(S){
  const d=shuffleDeck([...Array(52).keys()]);S.hand++;S.dealer=(S.dealer+1)%S.n;
  S.hands=S.score.map(()=>sortHand(d.splice(0,5)));
  const k=d.findIndex(c=>!special(c)),up=d.splice(k,1)[0]; // the first card on the pile is a plain one
  return Object.assign(S,{phase:'play',turn:(S.dealer+1)%S.n,deck:d,pile:[up],want:suit(up),due:0,drew:-1,moves:0,last:null,result:null});
}
const nextHand=S=>deal(S);
const topCard=S=>S.pile[S.pile.length-1];
function fits(S,c){
  if(S.due)return[TWO,THREE,FOUR].includes(rank(c));
  return rank(c)===SEVEN||suit(c)===S.want||rank(c)===rank(topCard(S));
}
// after drawing a card only that card may be played
const legal=(S,p)=>S.hands[p].filter(c=>fits(S,c)&&(S.drew<0||c===S.drew));
const step=(S,k=1)=>{S.turn=(S.turn+k)%S.n;S.drew=-1;S.moves++};
function play(S,c,s){
  const p=S.turn;if(S.phase!=='play'||!legal(S,p).includes(c))return false;
  const wild=rank(c)===SEVEN;if(wild?!Number.isInteger(s)||s<0||s>3:s!=null)return false;
  S.hands[p]=S.hands[p].filter(x=>x!==c);S.pile.push(c);S.want=wild?s:suit(c);S.last={p,c,s:wild?s:-1};
  if(!S.hands[p].length){finish(S,p);return true}
  const r=rank(c);if(r===TWO)S.due+=2;else if(r===THREE)S.due+=3;else if(r===FOUR)S.due=0;
  step(S,r===ACE?2:1);return true;
}
function pull(S,p,n){ // takes cards from the stock; the pile is shuffled again when the stock is empty
  let got=[];while(got.length<n){if(!S.deck.length){if(S.pile.length<2)break;const t=S.pile.pop();S.deck=shuffleDeck(S.pile);S.pile=[t]}got.push(S.deck.pop())}
  S.hands[p]=sortHand([...S.hands[p],...got]);return got;
}
function draw(S){
  const p=S.turn;if(S.phase!=='play'||S.drew>=0)return false;
  if(S.due){const n=pull(S,p,S.due).length;S.due=0;S.last={p,n};step(S);return true}
  const g=pull(S,p,1);S.last={p,n:g.length};
  if(g.length&&fits(S,g[0])){S.drew=g[0];return true} // it fits: play it or keep it
  step(S);return true;
}
function hold(S){if(S.phase!=='play'||S.drew<0)return false;S.last={p:S.turn,kept:true};step(S);return true}
function finish(S,w){
  S.phase='over';const left=S.hands.map(h=>h.reduce((a,c)=>a+cost(c),0)),sum=left.reduce((a,b)=>a+b,0);
  S.score[w]+=sum;S.hist.push(S.score.map((_,i)=>i===w?sum:0));S.result={by:w,left,sum,win:S.score[w]>=S.target?w:-1};
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
const most=(S,h)=>[0,1,2,3].reduce((b,s)=>{const v=x=>h.filter(c=>suit(c)===x&&rank(c)!==SEVEN).length;return v(s)>v(b)?s:b},0);
function quick(S){
  const p=S.turn,L=legal(S,p),h=S.hands[p];if(!L.length)return S.drew>=0?{t:'keep'}:{t:'draw'};
  const n=(p+1)%S.n,near=S.hands[n].length<3,v=c=>{const r=rank(c),rest=h.filter(x=>x!==c);
    if(S.due)return r===FOUR?near?1:2:near?4:3;
    return(r===SEVEN?rest.length<2?6:-4:rest.filter(x=>suit(x)===suit(c)).length)+(r<2?near?6:1:r===ACE?near?5:S.n===2?2:.5:r===FOUR?-1:0)+cost(c)*.06};
  const c=L.reduce((a,b)=>v(b)>v(a)?b:a);return{t:'card',c,s:rank(c)===SEVEN?most(S,h.filter(x=>x!==c)):null};
}
const act=(S,m)=>m.t==='card'?play(S,m.c,m.s):m.t==='draw'?draw(S):hold(S);
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),deck:[...T.deck],pile:[...T.pile],score:T.score.map(()=>0),hist:[]});
function imagine(S,p){ // deals the cards p cannot see at random
  const seen=new Set([...S.hands[p],...S.pile]),un=mix([...Array(52).keys()].filter(c=>!seen.has(c)));
  return{...S,hands:S.hands.map((h,i)=>i===p?[...h]:un.splice(0,h.length)),deck:un,pile:S.pile.filter(c=>c>=0)};
}
function moves(S){
  const p=S.turn,L=legal(S,p),o=[];
  for(const c of L)if(rank(c)===SEVEN){const left=S.hands[p].filter(x=>x!==c),had=[0,1,2,3].filter(s=>left.some(x=>suit(x)===s));for(const s of had.length?had:[suit(c)])o.push({t:'card',c,s})}else o.push({t:'card',c,s:null});
  o.push(S.drew>=0?{t:'keep'}:{t:'draw'});return o;
}
function playOut(T,p){
  for(let k=0;k<90&&T.phase==='play';k++)act(T,quick(T));
  const left=T.hands.map(h=>h.reduce((a,c)=>a+cost(c),0)),sum=left.reduce((a,b)=>a+b,0);
  return T.phase!=='over'?-left[p]*.5:T.result.by===p?sum+12:-left[p]-sum/(T.n-1)*.5-6;
}
const DEALS={easy:0,normal:40,hard:220},same=(a,b)=>a.t===b.t&&a.c===b.c&&a.s===b.s;
// the sensible card is played unless another move does clearly better in the imagined hands
function choose(S,level){
  const o=moves(S),n=DEALS[level]??40,p=S.turn,q=quick(S);if(o.length===1)return o[0];
  if(!n){const m=Math.random()<.4?o[Math.random()*o.length|0]:q;return m.t!=='card'&&legal(S,p).length&&Math.random()<.7?q:m}
  const a=o.findIndex(m=>same(m,q)),sum=o.map(()=>0),sq=o.map(()=>0);if(a<0)return q;
  for(let k=0;k<n;k++){const T=imagine(S,p),v=o.map(m=>{const U=copy(T);act(U,m);return playOut(U,p)});v.forEach((x,i)=>{const d=x-v[a];sum[i]+=d;sq[i]+=d*d})}
  let best=a,far=0;o.forEach((m,i)=>{if(i===a)return;const av=sum[i]/n,se=Math.sqrt(Math.max(1e-9,sq[i]/n-av*av)/n),z=av-se*(level==='hard'?.5:1);if(z>far){far=z;best=i}});
  return o[best];
}
function autoMove(S,level){if(S.phase==='play')act(S,choose(S,level))}
return{use:f=>{shuffleDeck=f},NAMES:['Ana','Otto','Mira','Leo'],newGame,nextHand,act,autoMove};
})();
/* ---------- Tabinet ---------- */
const TABI=(()=>{
/* Tabinet: rules and computer players. A card is a number 0-51: suit = c/13|0, rank = c%13 (0 is the two, 12 the ace).
   Suits: 0 clubs, 1 diamonds, 2 spades, 3 hearts. Two players, or four in pairs (0 and 2 against 1 and 3).
   A card takes cards from the table that have its value, alone or added up: jack 12, queen 13, king 14, ace 1 or 11.
   Six cards each, then six more, until the deck is used up. Four cards lie on the table at the start. */
const suit=c=>c/13|0,rank=c=>c%13,ACE=12;
const mix=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let shuffleDeck=mix; // the game server puts a stronger shuffle here
const worth=c=>rank(c)===ACE?[1,11]:[rank(c)<9?rank(c)+2:rank(c)+3]; // ten is 10, jack 12, queen 13, king 14
const sortHand=h=>h.sort((a,b)=>rank(a)-rank(b)||a-b);
const C2=0,D10=13+8; // the two of clubs and the ten of diamonds
const points=c=>c===D10?2:c===C2||rank(c)>=8?1:0; // ten, jack, queen, king and ace count one

const newGame=o=>{const n=o&&o.players===4?4:2;return deal({n,target:o&&o.target||21,score:[0,0],hist:[],hand:0,dealer:Math.random()*n|0})};
function deal(S){
  const d=shuffleDeck([...Array(52).keys()]);S.hand++;S.dealer=(S.dealer+1)%S.n;
  Object.assign(S,{phase:'play',turn:(S.dealer+1)%S.n,table:d.splice(0,4),deck:d,hands:Array.from({length:S.n},()=>[]),won:[[],[]],sweeps:[0,0],taker:-1,last:null,moves:0,result:null});
  return serve(S);
}
const serve=S=>{S.hands=S.hands.map(()=>sortHand(S.deck.splice(0,6)));return S};
const nextHand=S=>deal(S);
// can these cards be split into groups that each add up to v? An ace on the table counts 1 or 11
function splits(cards,v){
  if(!cards.length)return true;const[a,...r]=cards;
  const go=(left,sum,rest)=>sum===v?splits([...left,...rest],v):rest.length>0&&(worth(rest[0]).some(w=>sum+w<=v&&go(left,sum+w,rest.slice(1)))||go([...left,rest[0]],sum,rest.slice(1)));
  return worth(a).some(w=>w<=v&&go([],w,r));
}
const takes=(c,cards)=>cards.length>0&&worth(c).some(v=>splits(cards,v));
// everything that a card could take; with a very full table only the first 4096 combinations are looked at
function options(S,c){const t=S.table,n=Math.min(12,t.length),o=[];for(let m=1;m<1<<n;m++){const x=t.filter((_,i)=>i<n&&m>>i&1);if(takes(c,x))o.push(x)}return o}
function play(S,c,cards=[]){
  const p=S.turn,t=p%2;if(S.phase!=='play'||!S.hands[p].includes(c)||!Array.isArray(cards)||new Set(cards).size!==cards.length||cards.some(x=>!S.table.includes(x)))return false;
  if(cards.length&&!takes(c,cards))return false;
  S.hands[p]=S.hands[p].filter(x=>x!==c);S.last={p,c,cards:[...cards],sweep:false};S.moves++;
  if(cards.length){S.table=S.table.filter(x=>!cards.includes(x));S.won[t].push(c,...cards);S.taker=p;if(!S.table.length){S.sweeps[t]++;S.last.sweep=true}}else S.table.push(c);
  S.turn=(p+1)%S.n;if(S.hands.every(h=>!h.length))S.deck.length?serve(S):finish(S);
  return true;
}
function finish(S){
  S.phase='over';if(S.taker>=0){S.won[S.taker%2].push(...S.table);S.table=[]} // the rest goes to whoever took last; that is no sweep
  const n=S.won.map(w=>w.length),r=[0,1].map(t=>{const cards=S.won[t].reduce((a,c)=>a+points(c),0),more=n[t]>n[1-t]?3:0;return{cards,more,sweeps:S.sweeps[t],count:n[t],sum:cards+more+S.sweeps[t]}});
  r.forEach((x,t)=>S.score[t]+=x.sum);S.hist.push(r.map(x=>x.sum));
  const[a,b]=S.score;S.result={r,win:Math.max(a,b)>=S.target&&a!==b?a>b?0:1:-1}; // an equal score means one more hand
}

/* ---------- computer players: they only use what a person at the table could know ---------- */
const gain=(c,x)=>points(c)+x.reduce((a,y)=>a+points(y),0)+(x.length+1)*.13;
// how easily the next player could take from this table; seen: cards that cannot be in another hand
function danger(table,gone){
  if(!table.length)return 0;const sum=table.reduce((a,c)=>a+worth(c)[0],0);let d=table.reduce((a,c)=>a+points(c)*.3,0);
  for(let r=0;r<13;r++){const left=[0,1,2,3].filter(s=>!gone.has(s*13+r)).length;if(left&&sum<=14&&takes(r,table))d+=left*.22}
  return d;
}
function quickList(S){
  const p=S.turn,o=[],gone=new Set([...S.hands[p],...S.table,...S.won[0],...S.won[1]]);
  for(const c of S.hands[p]){for(const x of options(S,c)){const rest=S.table.filter(y=>!x.includes(y));o.push({c,x,v:gain(c,x)+(rest.length?0:1)-danger(rest,gone)})}o.push({c,x:[],v:-points(c)*.6-danger([...S.table,c],gone)})}
  return o.sort((a,b)=>b.v-a.v);
}
const copy=T=>({...T,hands:T.hands.map(h=>[...h]),deck:[...T.deck],table:[...T.table],won:T.won.map(w=>[...w]),sweeps:[...T.sweeps],score:[0,0],hist:[]});
function imagine(S,p){
  const seen=new Set([...S.hands[p],...S.table,...S.won[0],...S.won[1]]),un=mix([...Array(52).keys()].filter(c=>!seen.has(c)));
  return{...S,hands:S.hands.map((h,i)=>i===p?[...h]:un.splice(0,h.length)),deck:un};
}
// plays on until the cards in hand are used up, and counts what the side of p has gained
function playOut(T,p){
  const t=p%2,v=q=>q.won[t].reduce((a,c)=>a+points(c),0)-q.won[1-t].reduce((a,c)=>a+points(c),0)+q.sweeps[t]-q.sweeps[1-t]+(q.won[t].length-q.won[1-t].length)*.1;
  let k=T.hands.reduce((a,h)=>a+h.length,0);while(k-->0&&T.phase==='play'){const m=quickList(T)[0];play(T,m.c,m.x)}
  return v(T);
}
const DEALS={easy:0,normal:5,hard:22};
function choose(S,level){
  const l=quickList(S),n=DEALS[level]??5,p=S.turn;if(l.length===1)return l[0];
  if(!n){const k=Math.random()<.35?Math.min(l.length,4)*Math.random()|0:0;return l[k]}
  const o=l.slice(0,level==='hard'?7:5),sum=o.map(m=>m.v*.01*n);
  for(let k=0;k<n;k++){const T=imagine(S,p);o.forEach((m,i)=>{const U=copy(T);play(U,m.c,m.x);sum[i]+=playOut(U,p)})}
  return o[sum.indexOf(Math.max(...sum))];
}
function autoMove(S,level){if(S.phase==='play'){const m=choose(S,level);play(S,m.c,m.x)}}
return{use:f=>{shuffleDeck=f},NAMES:['Nora','Leo','Mira','Otto'],newGame,nextHand,play,autoMove};
})();
/* ---------- Reversi ---------- */
const REVE=(()=>{
/* Reversi: the rules and the computer player, without any drawing. The page, the server and the tests use the same file.
   The board has 64 squares, row by row from the top: 1 is a disc of player 0, -1 one of player 1. A move is the number of a square.
   Whoever cannot turn over anything misses the turn; when nobody can, the game is over and the player with more discs wins */
const BOTS=['Alma','Bruno','Clara','Emil','Frida','Hugo'];
let rnd=Math.random;
const RAYS=Array.from({length:64},(_,q)=>{const r=q>>3,c=q&7,o=[];for(let dr=-1;dr<2;dr++)for(let dc=-1;dc<2;dc++)if(dr||dc){const a=[];for(let y=r+dr,x=c+dc;y>=0&&y<8&&x>=0&&x<8;y+=dr,x+=dc)a.push(y*8+x);if(a.length>1)o.push(a)}return o});
const startBoard=f=>{const b=Array(64).fill(0);b[28]=b[35]=f?-1:1;b[27]=b[36]=f?1:-1;return b}; // f: who starts. The starter's discs lie on the rising diagonal
function flips(b,p,q){
  const out=[];if(b[q])return out;const me=p?-1:1;
  for(const a of RAYS[q]){let n=0;while(n<a.length&&b[a[n]]===-me)n++;if(n&&n<a.length&&b[a[n]]===me)for(let i=0;i<n;i++)out.push(a[i])}
  return out;
}
function can(b,p,q){if(b[q])return false;const me=p?-1:1;for(const a of RAYS[q]){if(b[a[0]]!==-me)continue;let n=1;while(n<a.length&&b[a[n]]===-me)n++;if(n<a.length&&b[a[n]]===me)return true}return false}
const legal=(b,p)=>{const o=[];for(let q=0;q<64;q++)if(can(b,p,q))o.push(q);return o};
const count=(b,p)=>b.reduce((n,v)=>n+(v===(p?-1:1)?1:0),0);

/* ---------- a game ---------- */
function newGame({first=-1}={}){const f=first<0?rnd()*2|0:first;return setUp({hand:1},f)}
function setUp(S,first){return Object.assign(S,{b:startBoard(first),first,turn:first,phase:'play',moves:0,last:null,passed:-1,result:null})}
function nextHand(S){S.hand++;return setUp(S,1-S.first)}
const moves=S=>S.phase==='play'?legal(S.b,S.turn):[];
function play(S,q){
  if(!Number.isInteger(q)||q<0||q>63||S.phase!=='play')return false;const p=S.turn,f=flips(S.b,p,q);if(!f.length)return false;
  const me=p?-1:1;S.b[q]=me;for(const x of f)S.b[x]=me;S.last={p,q,flips:f};S.moves++;S.passed=-1;
  if(legal(S.b,1-p).length)S.turn=1-p;else if(legal(S.b,p).length)S.passed=1-p;
  else{const n=[count(S.b,0),count(S.b,1)];S.phase='over';S.turn=1-p;S.result={win:n[0]===n[1]?-1:n[0]>n[1]?0:1,n}}
  return true;
}

/* ---------- the computer: looks ahead, and counts exactly when few squares are free. The number of positions is limited ---------- */
const W8=[120,-25,18,6,-25,-45,-4,-3,18,-4,9,3,6,-3,3,2],WORTH=Array.from({length:64},(_,q)=>{const r=Math.min(q>>3,7-(q>>3)),c=Math.min(q&7,7-(q&7));return W8[r*4+c]});
const CORNER=[[0,[1,8,9]],[7,[6,14,15]],[56,[48,49,57]],[63,[54,55,62]]];
function value(b,p){
  let s=0,n=0;for(let q=0;q<64;q++)if(b[q]){n++;s+=b[q]*WORTH[q]}
  for(const[k,near]of CORNER)if(b[k])for(const q of near)if(b[q])s+=b[q]*-WORTH[q]+b[k]*8; // next to a corner that is taken, nothing is lost any more
  s+=(legal(b,0).length-legal(b,1).length)*(n<44?9:5);return p?-s:s;
}
let budget=0;
const set=(b,p,q)=>{const c=b.slice(),me=p?-1:1;for(const x of flips(b,p,q))c[x]=me;c[q]=me;return c};
function look(b,p,deep,lo,hi,exact,passed){
  if(--budget<0)return 0;if(!exact&&deep<=0)return value(b,p);
  const ms=legal(b,p);
  if(!ms.length){if(passed){const d=count(b,p)-count(b,1-p);return d?d*100+(d>0?5000:-5000):0}return-look(b,1-p,deep,-hi,-lo,exact,true)}
  ms.sort((x,y)=>WORTH[y]-WORTH[x]);
  for(const q of ms){const v=-look(set(b,p,q),1-p,deep-1,-hi,-lo,exact,false);if(v>lo){lo=v;if(lo>=hi)break}}
  return lo;
}
const SKILL={easy:[1,90,1500,0],normal:[3,22,8e3,6],hard:[8,2,26e3,10]}; // moves ahead, how much chance is in it, positions, free squares from which it counts to the end
function choose(S,level='normal'){
  const ms=moves(S);if(ms.length<2)return ms.length?ms[0]:-1;
  const[deep,noise,most,end]=SKILL[level]||SKILL.normal,p=S.turn,free=S.b.filter(v=>!v).length;
  let list=ms.map(q=>({q,v:WORTH[q],r:(rnd()-.5)*2*noise})).sort((a,b)=>b.v-a.v);
  const run=(d,exact)=>{const now=[];let lo=-1e6;for(const x of list){const v=-look(set(S.b,p,x.q),1-p,d-1,-1e6,-(lo-2*(exact?0:noise)),exact,false);if(budget<0)return false;now.push({...x,v:v+(exact?0:x.r)});if(v>lo)lo=v}list=now.sort((a,b)=>b.v-a.v);return true};
  budget=most;for(let d=1;d<=Math.min(deep,free);d++)if(!run(d,false))break;
  if(free<=end){budget=most*2;run(64,true)}
  return list[0].q;
}
function autoMove(S,level){const q=choose(S,level);return q>=0&&play(S,q)}
return{use:f=>{rnd=f},NAMES:BOTS,newGame,nextHand,play,autoMove};
})();
/* ---------- Nine Men's Morris ---------- */
const MORR=(()=>{
/* Nine Men's Morris: the rules and the computer player, without any drawing. The page, the server and the tests use the same file.
   The 24 points are numbered row by row from the top, so that point q and point 23-q lie opposite each other.
   1 is a piece of player 0, -1 one of player 1. A move is [from, to, take]: from is -1 while pieces are still being placed, take is -1 unless the move closes a mill */
const BOTS=['Alma','Bruno','Clara','Emil','Frida','Hugo'];
let rnd=Math.random;
const AT=[[0,0],[3,0],[6,0],[1,1],[3,1],[5,1],[2,2],[3,2],[4,2],[0,3],[1,3],[2,3],[4,3],[5,3],[6,3],[2,4],[3,4],[4,4],[1,5],[3,5],[5,5],[0,6],[3,6],[6,6]]; // column and row of each point
const LINES=[[0,1,2],[3,4,5],[6,7,8],[9,10,11],[12,13,14],[15,16,17],[18,19,20],[21,22,23],[0,9,21],[3,10,18],[6,11,15],[1,4,7],[16,19,22],[8,12,17],[5,13,20],[2,14,23]];
const NEAR=AT.map((_,q)=>[...new Set(LINES.flatMap(l=>{const i=l.indexOf(q);return i<0?[]:[l[i-1],l[i+1]].filter(x=>x!=null)}))]),THRU=AT.map((_,q)=>LINES.filter(l=>l.includes(q)).map(l=>l.filter(x=>x!==q)));
const mill=(b,q)=>{const v=b[q];return v!==0&&THRU[q].some(([x,y])=>b[x]===v&&b[y]===v)};
const count=(b,p)=>{const me=p?-1:1;let n=0;for(let q=0;q<24;q++)if(b[q]===me)n++;return n};
// pieces that may be taken: those outside mills, or any if all of them stand in mills
function preyOf(b,p){const me=p?-1:1,all=[];for(let q=0;q<24;q++)if(b[q]===me)all.push(q);const o=all.filter(q=>!mill(b,q));return o.length?o:all}
// all moves of a player. left: pieces that player still has to place
function legal(b,p,left,fly){
  const me=p?-1:1,out=[],add=(f,t)=>{if(f>=0)b[f]=0;b[t]=me;if(mill(b,t))for(const x of preyOf(b,1-p))out.push([f,t,x]);else out.push([f,t,-1]);b[t]=0;if(f>=0)b[f]=me};
  if(left){for(let t=0;t<24;t++)if(!b[t])add(-1,t);return out}
  const far=fly&&count(b,p)===3;
  for(let f=0;f<24;f++)if(b[f]===me)for(const t of far?AT.keys():NEAR[f])if(!b[t])add(f,t);
  return out;
}
const put=(b,m,p)=>{if(m[0]>=0)b[m[0]]=0;b[m[1]]=p?-1:1;if(m[2]>=0)b[m[2]]=0};

/* ---------- a game ---------- */
const keyOf=S=>S.b.join('')+S.turn;
function newGame({fly=true,first=-1}={}){const f=first<0?rnd()*2|0:first;return setUp({fly:!!fly,hand:1},f)}
function setUp(S,first){return Object.assign(S,{b:Array(24).fill(0),left:[9,9],first,turn:first,phase:'play',moves:0,quiet:0,seen:{},last:null,result:null})}
function nextHand(S){S.hand++;return setUp(S,1-S.first)}
const moves=S=>S.phase==='play'?legal(S.b,S.turn,S.left[S.turn],S.fly):[];
function play(S,m){
  if(!Array.isArray(m)||m.length!==3||S.phase!=='play')return false;const k=moves(S).find(x=>x[0]===m[0]&&x[1]===m[1]&&x[2]===m[2]);if(!k)return false;
  const p=S.turn,o=1-p;put(S.b,k,p);if(k[0]<0)S.left[p]--;S.last={p,m:[...k]};S.moves++;S.turn=o;
  if(k[0]<0||k[2]>=0){S.quiet=0;S.seen={}}else S.quiet++;
  const y=keyOf(S);S.seen[y]=(S.seen[y]||0)+1;
  if(count(S.b,o)+S.left[o]<3)finish(S,p,'two');else if(!legal(S.b,o,S.left[o],S.fly).length)finish(S,p,'stuck');
  else if(S.seen[y]>=3)finish(S,-1,'again');else if(S.quiet>=100)finish(S,-1,'quiet');
  return true;
}
function finish(S,win,why){S.phase='over';S.result={win,why}}

/* ---------- the computer: looks ahead, further on Hard. The number of positions is limited, so that it never takes long ---------- */
function value(b,p,left,fly){
  let s=0;const n=[count(b,0)+left[0],count(b,1)+left[1]];
  for(const[x,y,z]of LINES){const t=b[x]+b[y]+b[z];if(t===3)s+=14;else if(t===-3)s-=14;else if(t===2)s+=11;else if(t===-2)s-=11}
  for(let q=0;q<24;q++)if(b[q]){let f=0;for(const t of NEAR[q])if(!b[t])f++;s+=b[q]*(f*3+NEAR[q].length*1.5);if(!f)s-=b[q]*7}
  s+=(n[0]-n[1])*(60+(18-n[0]-n[1])*5);if(fly&&!left[0]&&n[0]===3)s+=12;if(fly&&!left[1]&&n[1]===3)s-=12;
  return p?-s:s;
}
let budget=0;
function look(b,p,left,fly,deep,lo,hi,ply){
  if(--budget<0)return 0;if(count(b,p)+left[p]<3)return-9000+ply;if(deep<=0)return value(b,p,left,fly);
  const ms=legal(b,p,left[p],fly);if(!ms.length)return-9000+ply;ms.sort((x,y)=>(y[2]>=0)-(x[2]>=0));
  for(const m of ms){const c=b.slice(),l=m[0]<0?p?[left[0],left[1]-1]:[left[0]-1,left[1]]:left;put(c,m,p);const v=-look(c,1-p,l,fly,deep-1,-hi,-lo,ply+1);if(v>lo){lo=v;if(lo>=hi)break}}
  return lo;
}
const SKILL={easy:[1,34,3e3],normal:[2,9,8e3],hard:[9,1,3e4]}; // moves ahead, how much chance is in it, positions
function choose(S,level='normal'){
  const ms=moves(S);if(ms.length<2)return ms[0]||null;
  const[deep,noise,most]=SKILL[level]||SKILL.normal,p=S.turn;budget=most;
  let list=ms.map(m=>({m,v:0,r:(rnd()-.5)*2*noise}));
  for(let d=1;d<=deep;d++){
    const now=[];let lo=-1e5;
    for(const x of list){const c=S.b.slice(),l=x.m[0]<0?p?[S.left[0],S.left[1]-1]:[S.left[0]-1,S.left[1]]:S.left;put(c,x.m,p);
      let v=-look(c,1-p,l,S.fly,d-1,-1e5,-(lo-2*noise),1);if(budget<0)break;
      if(x.m[0]>=0&&x.m[2]<0&&S.seen[c.join('')+(1-p)])v=v*.5; // a position seen before leads to a draw
      now.push({...x,v:v+x.r});if(v>lo)lo=v}
    if(budget<0&&now.length<list.length)break;
    list=now.sort((a,b)=>b.v-a.v);if(Math.abs(list[0].v)>8000)break;
  }
  return list[0].m;
}
function autoMove(S,level){const m=choose(S,level);return!!m&&play(S,m)}
return{use:f=>{rnd=f},NAMES:BOTS,newGame,nextHand,play,autoMove};
})();
/* ---------- Five in a Row: Milo's rules, unchanged, seen as two seats ---------- */
const FIVE=(()=>{
const module={exports:{}};
/* Five in a Row — pure rules engine and computer opponent.
   Runs in the browser (window.FiveInARow) and on the server
   (module.exports). No DOM, no storage, no network in this file.
   Original code written for fuxi.games. */
(function (root, factory) {
  var api = factory();
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.FiveInARow = api;
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  var SIZE = 15;
  var EMPTY = 0, DARK = 1, LIGHT = 2;
  var DIRS = [[1, 0], [0, 1], [1, 1], [1, -1]];
  var COLUMNS = 'ABCDEFGHIJKLMNO';

  function other(color) { return color === DARK ? LIGHT : DARK; }
  function inside(x, y) { return x >= 0 && y >= 0 && x < SIZE && y < SIZE; }
  function index(x, y) { return y * SIZE + x; }
  function coordinateName(x, y) { return COLUMNS[x] + String(y + 1); }

  function createGame(options) {
    options = options || {};
    var starter = options.starter === LIGHT ? LIGHT : DARK;
    return {
      size: SIZE,
      board: new Array(SIZE * SIZE).fill(EMPTY),
      turn: starter,
      starter: starter,
      moves: [],            // [{x, y, color}] in order played
      winner: EMPTY,        // DARK, LIGHT, or EMPTY
      winningLine: null,    // [{x, y} x5] once somebody wins
      draw: false,
      over: false
    };
  }

  function cloneGame(state) {
    return {
      size: state.size,
      board: state.board.slice(),
      turn: state.turn,
      starter: state.starter,
      moves: state.moves.map(function (m) { return { x: m.x, y: m.y, color: m.color }; }),
      winner: state.winner,
      winningLine: state.winningLine
        ? state.winningLine.map(function (p) { return { x: p.x, y: p.y }; }) : null,
      draw: state.draw,
      over: state.over
    };
  }

  /* The five (or first five of a longer line) through (x, y) for color,
     assuming a stone of that color sits there. Overline counts as a win. */
  function winningLineAt(board, x, y, color) {
    for (var d = 0; d < DIRS.length; d++) {
      var dx = DIRS[d][0], dy = DIRS[d][1];
      var line = [{ x: x, y: y }];
      var step, nx, ny;
      for (step = 1; step < SIZE; step++) {
        nx = x + dx * step; ny = y + dy * step;
        if (!inside(nx, ny) || board[index(nx, ny)] !== color) break;
        line.push({ x: nx, y: ny });
      }
      for (step = 1; step < SIZE; step++) {
        nx = x - dx * step; ny = y - dy * step;
        if (!inside(nx, ny) || board[index(nx, ny)] !== color) break;
        line.unshift({ x: nx, y: ny });
      }
      if (line.length >= 5) {
        var at = 0;
        for (var i = 0; i < line.length; i++) if (line[i].x === x && line[i].y === y) at = i;
        var start = Math.max(0, Math.min(at - 2, line.length - 5));
        return line.slice(start, start + 5);
      }
    }
    return null;
  }

  function isLegalMove(state, x, y) {
    return !state.over && inside(x, y) && state.board[index(x, y)] === EMPTY;
  }

  /* Applies a move for the side to move. Returns {ok:true, ...} or
     {ok:false, error:'outside'|'occupied'|'over'}. Mutates state. */
  function applyMove(state, x, y) {
    if (state.over) return { ok: false, error: 'over' };
    if (!inside(x, y)) return { ok: false, error: 'outside' };
    if (state.board[index(x, y)] !== EMPTY) return { ok: false, error: 'occupied' };
    var color = state.turn;
    state.board[index(x, y)] = color;
    state.moves.push({ x: x, y: y, color: color });
    var line = winningLineAt(state.board, x, y, color);
    if (line) {
      state.winner = color;
      state.winningLine = line;
      state.over = true;
    } else if (state.moves.length >= SIZE * SIZE) {
      state.draw = true;
      state.over = true;
    } else {
      state.turn = other(color);
    }
    return { ok: true, color: color, winner: state.winner, draw: state.draw, over: state.over };
  }

  /* Takes back the last move. Returns the removed move or null. */
  function undoMove(state) {
    var last = state.moves.pop();
    if (!last) return null;
    state.board[index(last.x, last.y)] = EMPTY;
    state.turn = last.color;
    state.winner = EMPTY;
    state.winningLine = null;
    state.draw = false;
    state.over = false;
    return last;
  }

  /* Empty points within two squares of an existing stone — the only
     points worth considering. Centre on an empty board. */
  function candidateMoves(state) {
    if (state.moves.length === 0) return [{ x: 7, y: 7 }];
    var seen = {}, out = [];
    for (var i = 0; i < state.moves.length; i++) {
      var m = state.moves[i];
      for (var dy = -2; dy <= 2; dy++) for (var dx = -2; dx <= 2; dx++) {
        var x = m.x + dx, y = m.y + dy;
        if (!inside(x, y) || state.board[index(x, y)] !== EMPTY) continue;
        var key = index(x, y);
        if (!seen[key]) { seen[key] = true; out.push({ x: x, y: y }); }
      }
    }
    return out;
  }

  /* Pattern score for placing `color` at (x, y): sum over every line of
     five squares through the point. A line holding an opponent stone is
     dead; otherwise it scores by how many friendly stones it would hold.
     Open fours and double threats score high naturally because several
     strong lines overlap. */
  var LINE_WEIGHT = [0, 2, 12, 90, 1200, 1000000];
  function lineScore(board, x, y, color) {
    var foe = other(color), total = 0;
    for (var d = 0; d < DIRS.length; d++) {
      var dx = DIRS[d][0], dy = DIRS[d][1];
      for (var offset = -4; offset <= 0; offset++) {
        var sx = x + dx * offset, sy = y + dy * offset;
        var ex = sx + dx * 4, ey = sy + dy * 4;
        if (!inside(sx, sy) || !inside(ex, ey)) continue;
        var mine = 1, blocked = false; // the stone we would place
        for (var s = 0; s < 5; s++) {
          var v = board[index(sx + dx * s, sy + dy * s)];
          if (v === foe) { blocked = true; break; }
          if (v === color) mine++;
        }
        if (!blocked) total += LINE_WEIGHT[mine];
      }
    }
    // Small pull toward the centre keeps openings sensible.
    var cx = Math.abs(x - 7), cy = Math.abs(y - 7);
    total += Math.max(0, 8 - (cx + cy)) * 0.4;
    return total;
  }

  function moveScore(state, x, y, color, defenceFactor) {
    var attack = lineScore(state.board, x, y, color);
    var defence = lineScore(state.board, x, y, other(color));
    return attack + defence * defenceFactor;
  }

  function rankedMoves(state, color, defenceFactor) {
    return candidateMoves(state)
      .map(function (m) {
        return { x: m.x, y: m.y, score: moveScore(state, m.x, m.y, color, defenceFactor) };
      })
      .sort(function (a, b) { return b.score - a.score; });
  }

  /* Picks a move for `color`. difficulty: 'easy' | 'normal' | 'hard'.
     rng is optional (defaults to Math.random) so tests can seed it. */
  function chooseMove(state, color, difficulty, rng) {
    rng = rng || Math.random;
    if (state.over) return null;
    if (state.moves.length === 0) return { x: 7, y: 7 };
    var ranked, pick;
    if (difficulty === 'easy') {
      // Sees immediate wins and blocks sometimes, but plays loosely:
      // weaker defence, noise, and picks from a wider shortlist.
      ranked = rankedMoves(state, color, 0.78).map(function (m) {
        return { x: m.x, y: m.y, score: m.score * (0.7 + rng() * 0.6) };
      }).sort(function (a, b) { return b.score - a.score; });
      pick = ranked[Math.floor(rng() * Math.min(4, ranked.length))];
      // Even on Easy, take a win that is staring at it.
      var win = rankedMoves(state, color, 0).filter(function (m) { return m.score >= 1000000; });
      if (win.length && rng() < 0.8) pick = win[0];
      return { x: pick.x, y: pick.y };
    }
    if (difficulty === 'hard') {
      ranked = rankedMoves(state, color, 1.08);
      // Double-threat awareness: bonus when one move makes two lines of
      // four-or-better potential, or blocks two enemy threats at once.
      ranked = ranked.map(function (m) {
        var bonus = 0;
        var atk = lineScore(state.board, m.x, m.y, color);
        var def = lineScore(state.board, m.x, m.y, other(color));
        if (atk >= 2400) bonus += atk * 0.6;
        if (def >= 2400) bonus += def * 0.6;
        return { x: m.x, y: m.y, score: m.score + bonus };
      }).sort(function (a, b) { return b.score - a.score; });
      pick = ranked[0];
      return { x: pick.x, y: pick.y };
    }
    // Normal: solid attack and defence, a whisper of variety.
    ranked = rankedMoves(state, color, 0.95);
    var best = ranked[0].score;
    var near = ranked.filter(function (m) { return m.score >= best * 0.92; });
    pick = near[Math.floor(rng() * Math.min(3, near.length))];
    return { x: pick.x, y: pick.y };
  }

  /* A strong suggested move for the side to move (the Hint button). */
  function hintMove(state) {
    if (state.over) return null;
    return chooseMove(state, state.turn, 'hard', function () { return 0; });
  }

  return {
    SIZE: SIZE, EMPTY: EMPTY, DARK: DARK, LIGHT: LIGHT,
    other: other, inside: inside, coordinateName: coordinateName,
    createGame: createGame, cloneGame: cloneGame,
    winningLineAt: winningLineAt, isLegalMove: isLegalMove,
    applyMove: applyMove, undoMove: undoMove,
    candidateMoves: candidateMoves, lineScore: lineScore,
    moveScore: moveScore, rankedMoves: rankedMoves,
    chooseMove: chooseMove, hintMove: hintMove
  };
});

const FiveInARow=module.exports;
/* Five in a Row for fuxi.games: the rules and the computer player are Milo's, in five-in-a-row/rules.js, used without changes.
   This file only sees them as two seats, like the other board games of the site: seat 0 and seat 1.
   Whoever starts a game has the dark stones; the seats swap colors after every game. A square is a number y*15+x */
const FR=typeof FiveInARow!=='undefined'?FiveInARow:module.require('../five-in-a-row/rules.js'); // not a plain require, so that the server bundle does not look for the file
const BOTS=['Alma','Bruno','Clara','Emil','Frida','Hugo'],SIZE=FR.SIZE,ALL=SIZE*SIZE;
let rnd=Math.random;
const colorOf=(S,p)=>p===S.first?FR.DARK:FR.LIGHT;
function newGame({first=-1}={}){const f=first<0?rnd()*2|0:first;return setUp({hand:1,wins:[0,0],draws:0},f)}
function setUp(S,first){return Object.assign(S,{g:FR.createGame({starter:FR.DARK}),first,turn:first,phase:'play',moves:0,last:null,result:null})}
function nextHand(S){S.hand++;return setUp(S,1-S.first)}
const vacant=(S,q)=>S.phase==='play'&&Number.isInteger(q)&&q>=0&&q<ALL&&!S.g.board[q];
function play(S,q){
  if(!vacant(S,q))return false;const p=S.turn,r=FR.applyMove(S.g,q%SIZE,q/SIZE|0);if(!r.ok)return false;
  S.last={p,q};S.moves++;
  if(r.over){S.phase='over';S.turn=1-p;const win=r.draw?-1:p;S.result={win,line:r.draw?[]:S.g.winningLine.map(m=>m.y*SIZE+m.x)};if(win<0)S.draws++;else S.wins[win]++}
  else S.turn=1-p;
  return true;
}
const toQ=m=>m?m.y*SIZE+m.x:-1;
const choose=(S,level='normal')=>S.phase==='play'?toQ(FR.chooseMove(S.g,S.g.turn,level,rnd)):-1;
const hint=S=>S.phase==='play'?toQ(FR.hintMove(S.g)):-1;
function autoMove(S,level){const q=choose(S,level);return q>=0&&play(S,q)}
const coord=q=>FR.coordinateName(q%SIZE,q/SIZE|0);
return{use:f=>{rnd=f},NAMES:BOTS,newGame,nextHand,play,autoMove};
})();
/* ---------- Gin Rummy: Milo's rules, unchanged. Each seat only sees its own hand ---------- */
const GIN=(()=>{
const module={exports:{}};
/* Gin Rummy — pure rules engine and computer opponent.
   Runs in the browser (window.GinRummy) and on the server
   (module.exports). No DOM, no storage, no network in this file.
   Randomness is injected: pass an rng function returning [0,1) to
   createMatch / nextHand, or use makeRng(seed) for a seeded stream
   (tests, and the server shuffle). Original code for fuxi.games.

   Cards are ids 0-51, same encoding as the site's other card games:
   suit = id / 13 | 0  (0 clubs, 1 diamonds, 2 spades, 3 hearts),
   id % 13 is 0='2' ... 8='10', 9=J, 10=Q, 11=K, 12=A.
   rankOf() returns 1 (ace, low) to 13 (king). Deadwood value is the
   rank, capped at 10, ace counts 1.

   Rules as implemented (classic, calm variant — see README):
   10 cards each, one upcard starts the discard pile, non-dealer draws
   first (no opening upcard-refusal round). Draw from stock or take the
   top discard, then discard. Knock with deadwood 10 or less, gin with
   0. Defender may lay off onto the knocker's melds (never against
   gin). Gin bonus 25, undercut bonus 25. If a player draws from the
   stock leaving only 2 stock cards and does not knock, the hand is a
   draw and the same dealer redeals. The loser of a hand deals the
   next one. First to the match target (100 or 200) wins the match.
   No shutout/game bonuses. */
(function (root, factory) {
  var api = factory();
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.GinRummy = api;
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  var GIN_BONUS = 25;
  var UNDERCUT_BONUS = 25;
  var KNOCK_LIMIT = 10;
  var STOCK_FLOOR = 2; // hand is a draw once the stock is down to this

  function makeRng(seed) {
    var s = (seed >>> 0) || 1;
    return function () {
      s = (s * 1664525 + 1013904223) >>> 0;
      return s / 4294967296;
    };
  }

  function suitOf(id) { return (id / 13) | 0; }
  function rankOf(id) { var r = id % 13; return r === 12 ? 1 : r + 2; } // 1..13, ace low
  function valueOf(id) { var r = rankOf(id); return r > 10 ? 10 : r; }
  function other(p) { return p === 0 ? 1 : 0; }

  /* ---------- melds and deadwood (the heart of the game) ---------- */

  function isMeld(cards) {
    if (!cards || cards.length < 3) return false;
    var i, r0 = rankOf(cards[0]), s0 = suitOf(cards[0]);
    var sameRank = true, sameSuit = true;
    var ranks = [];
    for (i = 0; i < cards.length; i++) {
      if (rankOf(cards[i]) !== r0) sameRank = false;
      if (suitOf(cards[i]) !== s0) sameSuit = false;
      ranks.push(rankOf(cards[i]));
    }
    if (sameRank) return cards.length <= 4;
    if (!sameSuit) return false;
    ranks.sort(function (a, b) { return a - b; });
    for (i = 1; i < ranks.length; i++) if (ranks[i] !== ranks[i - 1] + 1) return false;
    return true; // ace is 1, so Q-K-A is not a run
  }

  /* Every meld contained in a hand, as arrays of card ids.
     Sets come from rank groups, runs from consecutive same-suit ranks,
     so this stays small even for 11 cards. */
  function allMelds(hand) {
    var melds = [], i, j, k;
    var byRank = {}, bySuit = [[], [], [], []];
    for (i = 0; i < hand.length; i++) {
      var r = rankOf(hand[i]);
      (byRank[r] = byRank[r] || []).push(hand[i]);
      bySuit[suitOf(hand[i])].push(hand[i]);
    }
    for (var key in byRank) {
      var g = byRank[key];
      if (g.length >= 3) {
        for (i = 0; i < g.length; i++)
          for (j = i + 1; j < g.length; j++)
            for (k = j + 1; k < g.length; k++)
              melds.push([g[i], g[j], g[k]]);
        if (g.length === 4) melds.push(g.slice());
      }
    }
    for (var s = 0; s < 4; s++) {
      var cards = bySuit[s].slice().sort(function (a, b) { return rankOf(a) - rankOf(b); });
      // maximal consecutive stretches, then every sub-run of length >= 3
      var start = 0;
      for (i = 1; i <= cards.length; i++) {
        if (i === cards.length || rankOf(cards[i]) !== rankOf(cards[i - 1]) + 1) {
          for (j = start; j < i; j++)
            for (k = j + 3; k <= i; k++)
              melds.push(cards.slice(j, k));
          start = i;
        }
      }
    }
    return melds;
  }

  var evalCache = {};
  var evalCacheSize = 0;

  /* Best possible arrangement of a hand: minimum deadwood, with the
     melds and leftover deadwood cards that achieve it. Exact search
     (bitmask DP over the meld list), so overlapping set/run choices
     are resolved optimally. Ties prefer more melded cards. */
  function evaluateHand(hand) {
    var sorted = hand.slice().sort(function (a, b) { return a - b; });
    var cacheKey = sorted.join(',');
    var hit = evalCache[cacheKey];
    if (hit) return cloneEval(hit);

    var n = sorted.length;
    var melds = allMelds(sorted);
    var meldMasks = melds.map(function (m) {
      var mask = 0;
      m.forEach(function (id) { mask |= 1 << sorted.indexOf(id); });
      return mask;
    });
    var meldsByCard = [];
    for (var i = 0; i < n; i++) meldsByCard.push([]);
    meldMasks.forEach(function (mask, mi) {
      for (var b = 0; b < n; b++) if (mask & (1 << b)) meldsByCard[b].push(mi);
    });

    var size = 1 << n;
    var best = new Array(size).fill(-1);   // min deadwood for mask
    var choice = new Array(size).fill(-2); // -1 = leave lowest card dead, else meld index
    best[0] = 0;
    function solve(mask) {
      if (best[mask] >= 0) return best[mask];
      var low = 0;
      while (!(mask & (1 << low))) low++;
      // Option 1: lowest card stays deadwood.
      var value = valueOf(sorted[low]) + solve(mask & ~(1 << low));
      var pick = -1;
      // Option 2: lowest card is in some meld.
      var list = meldsByCard[low];
      for (var t = 0; t < list.length; t++) {
        var mm = meldMasks[list[t]];
        if ((mm & mask) !== mm) continue;
        var v = solve(mask & ~mm);
        if (v < value) { value = v; pick = list[t]; }
      }
      best[mask] = value;
      choice[mask] = pick;
      return value;
    }
    var full = size - 1;
    var deadwood = solve(full);

    var outMelds = [], deadCards = [], mask = full;
    while (mask) {
      var low2 = 0;
      while (!(mask & (1 << low2))) low2++;
      var pick2 = choice[mask];
      if (pick2 === -1) {
        deadCards.push(sorted[low2]);
        mask &= ~(1 << low2);
      } else {
        outMelds.push(melds[pick2].slice());
        mask &= ~meldMasks[pick2];
      }
    }
    var result = { deadwood: deadwood, melds: outMelds, deadwoodCards: deadCards };
    if (evalCacheSize > 8000) { evalCache = {}; evalCacheSize = 0; }
    evalCache[cacheKey] = cloneEval(result);
    evalCacheSize++;
    return result;
  }
  function cloneEval(e) {
    return {
      deadwood: e.deadwood,
      melds: e.melds.map(function (m) { return m.slice(); }),
      deadwoodCards: e.deadwoodCards.slice()
    };
  }
  function deadwoodOf(hand) { return evaluateHand(hand).deadwood; }

  /* Can these defender cards all be laid off onto the knocker's melds?
     Each card must extend one meld: the fourth card of a set, or a
     same-suit card continuing a run (chains allowed, e.g. 3 and 2
     onto 4-5-6, and both ends at once). Assignment is searched, since
     a card might fit a set or a run. */
  function canLayOff(cards, knockerMelds) {
    if (!cards.length) return true;
    var assigned = knockerMelds.map(function () { return []; });
    // Partial assignment: only prune on suit/rank clashes. A run being
    // extended by a chain (2 and 3 onto 4-5-6) has a gap until both
    // cards are placed, so consecutiveness is checked at the end.
    function meldStillPossible(mi) {
      var meld = knockerMelds[mi], extra = assigned[mi];
      if (!extra.length) return true;
      var isSet = rankOf(meld[0]) === rankOf(meld[1]);
      var i;
      if (isSet) {
        if (meld.length + extra.length > 4) return false;
        for (i = 0; i < extra.length; i++) if (rankOf(extra[i]) !== rankOf(meld[0])) return false;
        return true;
      }
      var seen = {};
      meld.forEach(function (id) { seen[rankOf(id)] = true; });
      for (i = 0; i < extra.length; i++) {
        if (suitOf(extra[i]) !== suitOf(meld[0])) return false;
        if (seen[rankOf(extra[i])]) return false;
        seen[rankOf(extra[i])] = true;
      }
      return true;
    }
    function meldComplete(mi) {
      var meld = knockerMelds[mi], extra = assigned[mi];
      if (!extra.length) return true;
      var isSet = rankOf(meld[0]) === rankOf(meld[1]);
      if (isSet) return meldStillPossible(mi);
      var ranks = meld.concat(extra).map(rankOf).sort(function (a, b) { return a - b; });
      for (var i = 1; i < ranks.length; i++)
        if (ranks[i] !== ranks[i - 1] + 1) return false;
      return true;
    }
    function place(idx) {
      if (idx === cards.length)
        return knockerMelds.every(function (_, mi) { return meldComplete(mi); });
      for (var mi = 0; mi < knockerMelds.length; mi++) {
        assigned[mi].push(cards[idx]);
        if (meldStillPossible(mi) && place(idx + 1)) return true;
        assigned[mi].pop();
      }
      return false;
    }
    return place(0);
  }

  /* Defender's best outcome against a knock (not gin): choose melds
     and layoff cards together to minimise remaining deadwood.
     Only cards that could plausibly lay off are tried as layoff
     candidates; every subset of those is checked exactly. */
  function defendHand(hand, knockerMelds) {
    var candidates = hand.filter(function (id) {
      return knockerMelds.some(function (meld) {
        var isSet = rankOf(meld[0]) === rankOf(meld[1]);
        return isSet ? rankOf(id) === rankOf(meld[0]) : suitOf(id) === suitOf(meld[0]);
      });
    });
    var bestResult = null;
    var subsets = 1 << candidates.length;
    for (var s = 0; s < subsets; s++) {
      var layoff = [];
      for (var b = 0; b < candidates.length; b++)
        if (s & (1 << b)) layoff.push(candidates[b]);
      if (layoff.length && !canLayOff(layoff, knockerMelds)) continue;
      var rest = hand.filter(function (id) { return layoff.indexOf(id) === -1; });
      var ev = evaluateHand(rest);
      if (!bestResult || ev.deadwood < bestResult.deadwood ||
          (ev.deadwood === bestResult.deadwood && layoff.length > bestResult.layoff.length)) {
        bestResult = {
          deadwood: ev.deadwood,
          melds: ev.melds,
          deadwoodCards: ev.deadwoodCards,
          layoff: layoff
        };
      }
    }
    return bestResult;
  }

  /* ---------- match / hand state ---------- */

  function shuffledDeck(rng) {
    var deck = [];
    for (var i = 0; i < 52; i++) deck.push(i);
    for (var j = deck.length - 1; j > 0; j--) {
      var k = Math.floor(rng() * (j + 1));
      var t = deck[j]; deck[j] = deck[k]; deck[k] = t;
    }
    return deck;
  }

  function dealHand(state, rng) {
    var deck = shuffledDeck(rng);
    state.hands = [[], []];
    for (var i = 0; i < 10; i++) {
      state.hands[other(state.dealer)].push(deck.pop());
      state.hands[state.dealer].push(deck.pop());
    }
    state.discardPile = [deck.pop()]; // the upcard
    state.stock = deck;
    state.turn = other(state.dealer); // non-dealer draws first
    state.phase = 'draw';             // 'draw' | 'discard' | 'handOver' | 'matchOver'
    state.drawnCard = null;           // card just drawn this turn
    state.drawnFrom = null;           // 'stock' | 'discard'
    state.turnCount = 0;
    state.takenDiscards = [[], []];  // public: cards each player took from the pile
    state.result = null;
    return state;
  }

  function createMatch(options, rng) {
    options = options || {};
    rng = rng || Math.random;
    var state = {
      target: options.target === 200 ? 200 : 100,
      scores: [0, 0],
      dealer: options.dealer === 0 ? 0 : 1, // default: Otto deals, you draw first
      handNumber: 1,
      hands: [[], []], stock: [], discardPile: [],
      turn: 0, phase: 'draw', drawnCard: null, drawnFrom: null,
      turnCount: 0, takenDiscards: [[], []], result: null,
      matchWinner: null
    };
    return dealHand(state, rng);
  }

  /* Start the next hand after a hand (not the match) has ended.
     Loser deals; after a drawn hand the same dealer redeals. */
  function nextHand(state, rng) {
    if (state.phase === 'matchOver') return { ok: false, error: 'match-over' };
    if (state.phase !== 'handOver') return { ok: false, error: 'hand-not-over' };
    rng = rng || Math.random;
    if (state.result && state.result.winner !== null && state.result.winner !== undefined)
      state.dealer = other(state.result.winner);
    state.handNumber++;
    dealHand(state, rng);
    return { ok: true, dealer: state.dealer };
  }

  function topDiscard(state) {
    return state.discardPile.length ? state.discardPile[state.discardPile.length - 1] : null;
  }

  function drawCard(state, player, source) {
    if (state.phase === 'handOver' || state.phase === 'matchOver')
      return { ok: false, error: 'hand-over' };
    if (state.phase !== 'draw') return { ok: false, error: 'not-draw-phase' };
    if (player !== state.turn) return { ok: false, error: 'not-your-turn' };
    var card;
    if (source === 'discard') {
      if (!state.discardPile.length) return { ok: false, error: 'discard-empty' };
      card = state.discardPile.pop();
      state.takenDiscards[player].push(card);
    } else if (source === 'stock') {
      if (!state.stock.length) return { ok: false, error: 'stock-empty' };
      card = state.stock.pop();
    } else {
      return { ok: false, error: 'bad-source' };
    }
    state.hands[player].push(card);
    state.drawnCard = card;
    state.drawnFrom = source;
    state.phase = 'discard';
    return { ok: true, card: card, source: source, stockLeft: state.stock.length };
  }

  function scoreKnock(state, knocker, discard) {
    var defender = other(knocker);
    var kEv = evaluateHand(state.hands[knocker]);
    var gin = kEv.deadwood === 0;
    var dBefore = evaluateHand(state.hands[defender]);
    var dAfter, layoff;
    if (gin) {
      dAfter = dBefore; layoff = [];
    } else {
      var defended = defendHand(state.hands[defender], kEv.melds);
      dAfter = defended; layoff = defended.layoff;
    }
    var winner, points, type;
    if (gin) {
      winner = knocker; type = 'gin';
      points = dAfter.deadwood + GIN_BONUS;
    } else if (dAfter.deadwood > kEv.deadwood) {
      winner = knocker; type = 'knock';
      points = dAfter.deadwood - kEv.deadwood;
    } else {
      winner = defender; type = 'undercut';
      points = (kEv.deadwood - dAfter.deadwood) + UNDERCUT_BONUS;
    }
    state.scores[winner] += points;
    var result = {
      type: type,
      knocker: knocker,
      winner: winner,
      points: points,
      discard: discard,
      ginBonus: gin ? GIN_BONUS : 0,
      undercutBonus: type === 'undercut' ? UNDERCUT_BONUS : 0,
      knockerDeadwood: kEv.deadwood,
      defenderDeadwoodBefore: dBefore.deadwood,
      defenderDeadwoodAfter: dAfter.deadwood,
      layoff: layoff.slice(),
      melds: [], deadwoodCards: [], hands: []
    };
    result.melds[knocker] = kEv.melds;
    result.melds[defender] = dAfter.melds;
    result.deadwoodCards[knocker] = kEv.deadwoodCards;
    result.deadwoodCards[defender] = dAfter.deadwoodCards;
    result.hands[knocker] = state.hands[knocker].slice();
    result.hands[defender] = state.hands[defender].slice();
    return result;
  }

  /* Discard one card. Pass {knock:true} to knock (or go gin) with it.
     Knocking is only legal if the remaining 10 cards have deadwood
     10 or less; an illegal knock changes nothing. */
  function discardCard(state, player, card, options) {
    options = options || {};
    if (state.phase === 'handOver' || state.phase === 'matchOver')
      return { ok: false, error: 'hand-over' };
    if (state.phase !== 'discard') return { ok: false, error: 'not-discard-phase' };
    if (player !== state.turn) return { ok: false, error: 'not-your-turn' };
    var idx = state.hands[player].indexOf(card);
    if (idx === -1) return { ok: false, error: 'card-not-in-hand' };

    var remaining = state.hands[player].filter(function (id) { return id !== card; });
    var ev = evaluateHand(remaining);
    if (options.knock && ev.deadwood > KNOCK_LIMIT)
      return { ok: false, error: 'knock-too-high', deadwood: ev.deadwood };

    state.hands[player] = remaining;
    state.discardPile.push(card);
    state.drawnCard = null;
    state.drawnFrom = null;
    state.turnCount++;

    if (options.knock) {
      state.result = scoreKnock(state, player, card);
      if (state.scores[state.result.winner] >= state.target) {
        state.phase = 'matchOver';
        state.matchWinner = state.result.winner;
      } else {
        state.phase = 'handOver';
      }
      return { ok: true, card: card, knock: true, gin: ev.deadwood === 0,
               deadwood: ev.deadwood, result: state.result, phase: state.phase };
    }

    if (state.stock.length <= STOCK_FLOOR) {
      // Stock is down to two cards and nobody knocked: drawn hand.
      state.result = {
        type: 'draw', knocker: null, winner: null, points: 0, discard: card,
        ginBonus: 0, undercutBonus: 0,
        knockerDeadwood: null, defenderDeadwoodBefore: null, defenderDeadwoodAfter: null,
        layoff: [],
        melds: [evaluateHand(state.hands[0]).melds, evaluateHand(state.hands[1]).melds],
        deadwoodCards: [evaluateHand(state.hands[0]).deadwoodCards,
                        evaluateHand(state.hands[1]).deadwoodCards],
        hands: [state.hands[0].slice(), state.hands[1].slice()]
      };
      state.phase = 'handOver';
      return { ok: true, card: card, knock: false, deadwood: ev.deadwood,
               result: state.result, phase: state.phase };
    }

    state.turn = other(player);
    state.phase = 'draw';
    return { ok: true, card: card, knock: false, deadwood: ev.deadwood, phase: state.phase };
  }

  /* ---------- computer opponent and hints ---------- */

  /* How promising the deadwood cards are: pairs and near-runs can
     become melds. Higher is better. Small compared with deadwood. */
  function potentialOf(hand, ev) {
    var dead = ev.deadwoodCards, score = 0;
    dead.forEach(function (id) {
      hand.forEach(function (o) {
        if (o === id) return;
        if (rankOf(o) === rankOf(id)) score += 1.6;                       // pair
        else if (suitOf(o) === suitOf(id)) {
          var gap = Math.abs(rankOf(o) - rankOf(id));
          if (gap === 1) score += 1.4;                                    // touching
          else if (gap === 2) score += 0.7;                               // one gap
        }
      });
    });
    return score;
  }

  /* Danger of discarding a card: it may help the opponent, especially
     near cards they were seen taking from the discard pile, and high
     cards are the ones that hurt if the opponent knocks... no, those
     hurt us in hand. Danger here is purely "feeds the opponent". */
  function discardDanger(state, player, card) {
    var danger = 0;
    state.takenDiscards[other(player)].forEach(function (taken) {
      if (rankOf(taken) === rankOf(card)) danger += 2.2;
      else if (suitOf(taken) === suitOf(card) &&
               Math.abs(rankOf(taken) - rankOf(card)) <= 2) danger += 1.6;
    });
    // Cards whose mates are already gone are safer to throw.
    var gone = {};
    state.discardPile.forEach(function (id) { gone[id] = true; });
    var matesGone = 0;
    for (var s = 0; s < 4; s++) {
      if (s === suitOf(card)) continue;
      var mate = s * 13 + (card % 13);
      if (gone[mate]) matesGone++;
    }
    danger -= matesGone * 0.35;
    return danger;
  }

  /* Score of a 10-card hand after a discard: lower is better. */
  function handCost(state, player, hand10, discarded, difficulty) {
    var ev = evaluateHand(hand10);
    var cost = ev.deadwood * 2 - potentialOf(hand10, ev);
    if (difficulty === 'hard') cost += discardDanger(state, player, discarded) * 1.4;
    else if (difficulty === 'normal') cost += discardDanger(state, player, discarded) * 0.6;
    return { cost: cost, deadwood: ev.deadwood, ev: ev };
  }

  function bestDiscard(state, player, difficulty) {
    var hand = state.hands[player];
    var options = hand.map(function (card) {
      var rest = hand.filter(function (id) { return id !== card; });
      var scored = handCost(state, player, rest, card, difficulty);
      return { card: card, cost: scored.cost, deadwood: scored.deadwood };
    });
    options.sort(function (a, b) { return a.cost - b.cost; });
    return options;
  }

  function shouldKnock(state, player, deadwood, difficulty, rng) {
    if (deadwood > KNOCK_LIMIT) return false;
    if (deadwood === 0) return true; // always gin
    var stock = state.stock.length;
    var myScore = state.scores[player], oppScore = state.scores[other(player)];
    if (difficulty === 'easy') return rng() < 0.75; // knocks early, sometimes waits
    if (deadwood <= 4) return true;
    if (stock <= 8) return true;                    // late: take the points
    if (oppScore >= state.target - 15 && deadwood <= 8) return true;
    if (myScore + (KNOCK_LIMIT - deadwood) >= state.target && deadwood <= 7) return true;
    if (difficulty === 'hard') {
      if (deadwood <= 6 && stock <= 22) return true;
      if (deadwood <= 8 && stock <= 14) return true;
      return false;
    }
    // normal
    if (deadwood <= 7 && stock <= 20) return true;
    if (deadwood <= 9 && stock <= 12) return true;
    return false;
  }

  /* Choose a discard for the player who has just drawn (11 cards).
     Returns {card, knock, deadwood}. Never re-discards the card just
     taken from the pile unless that goes gin or knocks. */
  function chooseDiscard(state, player, difficulty, rng) {
    difficulty = difficulty || 'normal';
    rng = rng || Math.random;
    var options = bestDiscard(state, player, difficulty);
    var usable = options.filter(function (o) {
      return !(state.drawnFrom === 'discard' && o.card === state.drawnCard &&
               o.deadwood > 0);
    });
    if (!usable.length) usable = options;
    var pick = usable[0];
    if (difficulty === 'easy' && usable.length > 2 && rng() < 0.3) {
      pick = usable[Math.floor(rng() * Math.min(4, usable.length))];
    } else if (difficulty === 'normal' && usable.length > 1 && rng() < 0.08) {
      pick = usable[1];
    }
    return {
      card: pick.card,
      knock: shouldKnock(state, player, pick.deadwood, difficulty, rng),
      deadwood: pick.deadwood
    };
  }

  /* Choose where to draw from. Returns {source, card, reason} where
     reason is a code the page turns into a sentence. */
  function chooseDraw(state, player, difficulty, rng) {
    difficulty = difficulty || 'normal';
    rng = rng || Math.random;
    var top = topDiscard(state);
    if (top === null) return { source: 'stock', card: null, reason: 'drawStock' };
    var hand = state.hands[player];
    var now = evaluateHand(hand);
    var nowCost = now.deadwood * 2 - potentialOf(hand, now);
    // Best hand reachable by taking the top discard then discarding.
    var withTop = hand.concat([top]);
    var bestCost = Infinity, bestDeadwood = Infinity;
    withTop.forEach(function (card) {
      if (card === top) return;
      var rest = withTop.filter(function (id) { return id !== card; });
      var scored = handCost(state, player, rest, card, difficulty);
      if (scored.cost < bestCost) { bestCost = scored.cost; bestDeadwood = scored.deadwood; }
    });
    var gain = nowCost - bestCost;
    var threshold = difficulty === 'easy' ? 7 : difficulty === 'hard' ? 1.2 : 2.5;
    // Late in the hand, a knockable hand is worth taking for.
    if (bestDeadwood <= KNOCK_LIMIT && state.stock.length <= 10) threshold = Math.min(threshold, 0.5);
    if (bestDeadwood === 0) threshold = -Infinity;
    var take = gain > threshold;
    if (difficulty === 'easy' && rng() < 0.15) take = !take;
    return take
      ? { source: 'discard', card: top, reason: bestDeadwood < now.deadwood ? 'drawDiscardMeld' : 'drawDiscard' }
      : { source: 'stock', card: null, reason: 'drawStock' };
  }

  /* One full computer turn: draw, then discard (maybe knocking).
     Used by tests and simulations; the page animates the two steps
     separately with chooseDraw / chooseDiscard. */
  function aiTurn(state, player, difficulty, rng) {
    var draw = chooseDraw(state, player, difficulty, rng);
    var drawn = drawCard(state, player, draw.source);
    if (!drawn.ok) return drawn;
    var choice = chooseDiscard(state, player, difficulty, rng);
    var discarded = discardCard(state, player, choice.card, { knock: choice.knock });
    if (!discarded.ok) return discarded;
    return {
      ok: true, drewFrom: draw.source, drewCard: drawn.card,
      discard: choice.card, knock: choice.knock,
      deadwood: discarded.deadwood, result: state.result, phase: state.phase
    };
  }

  /* A suggestion for the human player, as data plus a reason code:
     'gin' | 'knock' | 'discardHigh' | 'keepPairs' |
     'drawDiscardMeld' | 'drawDiscard' | 'drawStock'. */
  function hintFor(state, player) {
    if (state.phase === 'draw' && state.turn === player) {
      var d = chooseDraw(state, player, 'hard', function () { return 0.5; });
      return { action: 'draw', source: d.source, card: d.card, reason: d.reason };
    }
    if (state.phase === 'discard' && state.turn === player) {
      var options = bestDiscard(state, player, 'hard').filter(function (o) {
        return !(state.drawnFrom === 'discard' && o.card === state.drawnCard &&
                 o.deadwood > 0);
      });
      var pick = options[0];
      var reason = 'keepPairs';
      if (pick.deadwood === 0) reason = 'gin';
      else if (pick.deadwood <= KNOCK_LIMIT &&
               shouldKnock(state, player, pick.deadwood, 'hard', function () { return 0.5; }))
        reason = 'knock';
      else if (valueOf(pick.card) >= 9) reason = 'discardHigh';
      return {
        action: 'discard', card: pick.card,
        knock: reason === 'gin' || reason === 'knock',
        deadwood: pick.deadwood, reason: reason
      };
    }
    return null;
  }

  return {
    GIN_BONUS: GIN_BONUS,
    UNDERCUT_BONUS: UNDERCUT_BONUS,
    KNOCK_LIMIT: KNOCK_LIMIT,
    makeRng: makeRng,
    suitOf: suitOf, rankOf: rankOf, valueOf: valueOf,
    isMeld: isMeld, allMelds: allMelds,
    evaluateHand: evaluateHand, deadwoodOf: deadwoodOf,
    canLayOff: canLayOff, defendHand: defendHand,
    createMatch: createMatch, nextHand: nextHand,
    topDiscard: topDiscard, drawCard: drawCard, discardCard: discardCard,
    chooseDraw: chooseDraw, chooseDiscard: chooseDiscard,
    aiTurn: aiTurn, hintFor: hintFor
  };
});

const GinRummy=module.exports;
/* Gin Rummy for two: Milo's engine (gin-rummy/rules.js) with what the page and the server need around it.
   The rules and the computer are the engine's own; this only takes turns, keeps the last event and names the computer players.
   ev is what just happened: {k:'draw',p,from,c} or {k:'discard',p,c,knock}. A card drawn from the stock is never in it (c is -1),
   so that the other player does not see it. step counts the actions, so that a page sees when something new happened */
const GR=typeof GinRummy!=='undefined'?GinRummy:module.require('../gin-rummy/rules.js'); // not a plain require, so that the server bundle does not look for the file
const BOTS=['Otto','Mira','Nora','Leo','Ida','Sam'];
let rnd=Math.random;
const ended=S=>S.phase==='handOver'||S.phase==='matchOver';
function newGame({target=100}={}){const S=GR.createMatch({target:target===200?200:100},rnd);S.hand=S.handNumber;S.ev=null;S.step=0;return S}
// the next hand, or a new match with the same target once the match is won
function nextHand(S){
  if(S.phase==='matchOver'){const n=newGame({target:S.target});n.step=S.step+1;for(const k in S)delete S[k];return Object.assign(S,n)}
  if(!GR.nextHand(S,rnd).ok)return S;S.hand=S.handNumber;S.ev=null;S.step++;return S;
}
function draw(S,from){
  if(from!=='stock'&&from!=='discard')return false;const p=S.turn,r=GR.drawCard(S,p,from);if(!r.ok)return false;
  S.ev={k:'draw',p,from,c:from==='discard'?r.card:-1};S.step++;return true;
}
function discard(S,c,knock){
  if(!Number.isInteger(c))return false;const p=S.turn,r=GR.discardCard(S,p,c,{knock:!!knock});if(!r.ok)return false;
  S.ev={k:'discard',p,c,knock:!!knock};S.step++;return true;
}
// the computer: one step, a draw or a discard. Without a level (time ran out), the whole turn at once at Normal strength
function autoMove(S,level){
  if(ended(S))return false;const p=S.turn,lv=level||'normal';
  if(S.phase==='draw'){draw(S,GR.chooseDraw(S,p,lv,rnd).source);if(level)return true}
  if(S.phase==='discard'){const d=GR.chooseDiscard(S,p,lv,rnd);return discard(S,d.card,d.knock)}
  return false;
}
return{use:f=>{rnd=f},NAMES:BOTS,newGame,nextHand,draw,discard,autoMove};
})();
/* ---------- Nu te supăra, frate!: Milo's rules, unchanged. Nothing is hidden; the server rolls the die ---------- */
const NTS=(()=>{
const module={exports:{}};
/* Nu te supăra, frate! — pure rules engine + computer player.
   Runs in the browser (window.NuTeSuparaRules) and on the server
   (module.exports). No DOM, no timers, no storage.
   Dice randomness is injected: pass an rng() returning [0,1) to
   rollDice/chooseMove, or use makeRng(seed) for a seeded stream.
   The server must supply its own authoritative rng for online play.

   Board model
   - 4 colours, 4 pawns each. Pawn progress: -1 yard, 0 start square,
     0..51 around the 52-square track, 52..56 home column, 57 finished.
   - Exact roll needed to finish (57); overshoot cannot move that pawn.
   - Rolling a six gives another roll (no three-six penalty: calm
     family rules). Entering a pawn from the yard needs a six.
   - Landing on a single opponent pawn on a non-safe square captures
     it back to its yard. Start squares and star squares are safe.
   - Two or more pawns of one colour on a square cannot be captured
     (a friendly stack is safe) and never block passing, so the game
     keeps flowing. Documented casual variant; easy to change here.
*/
(function (global) {
  'use strict';

  var TRACK_LENGTH = 52;
  var HOME_START = 52;      // first home-column progress
  var FINISH = 57;          // exact progress to finish a pawn
  var PAWNS_PER_PLAYER = 4;
  var START_INDEX = [0, 13, 26, 39];           // track index per colour
  var SAFE_INDEX = [0, 8, 13, 21, 26, 34, 39, 47]; // starts + stars
  var COLOURS = ['red', 'green', 'yellow', 'blue'];
  var SYMBOLS = ['●', '▲', '■', '◆']; // shape per colour, not colour alone
  var DEFAULT_NAMES = ['You', 'Mira', 'Otto', 'Nora'];
  var DEFAULT_TYPES = ['human', 'computer', 'computer', 'computer'];

  function makeRng(seed) {
    var a = (seed >>> 0) || 1;
    return function () {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      var t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function clone(state) { return JSON.parse(JSON.stringify(state)); }

  /* seats: array of 4 entries, each 'human' | 'computer' | 'off'
     (or {type, name}). At least two active seats. */
  function createGame(seats) {
    var players = [];
    for (var i = 0; i < 4; i++) {
      var s = seats && seats[i];
      var type = !s ? DEFAULT_TYPES[i] : (typeof s === 'string' ? s : s.type || DEFAULT_TYPES[i]);
      var name = (s && typeof s === 'object' && s.name) || DEFAULT_NAMES[i];
      players.push({
        colour: COLOURS[i], symbol: SYMBOLS[i], name: name, type: type,
        active: type !== 'off',
        pawns: [-1, -1, -1, -1]
      });
    }
    var active = players.filter(function (p) { return p.active; }).length;
    if (active < 2) throw new Error('At least two players are needed.');
    var first = players.findIndex(function (p) { return p.active; });
    return {
      players: players, turn: first, phase: 'roll', dice: null,
      winner: null, rankings: null, rollCount: 0, lastEvent: null
    };
  }

  function trackIndex(colourIdx, progress) {
    if (progress < 0 || progress > 51) return null;
    return (START_INDEX[colourIdx] + progress) % TRACK_LENGTH;
  }
  function isSafeTrack(idx) { return SAFE_INDEX.indexOf(idx) !== -1; }

  /* Pawns of other active players sharing a track square. */
  function occupants(state, idx, exceptColour) {
    var out = [];
    state.players.forEach(function (p, ci) {
      if (!p.active || ci === exceptColour) return;
      p.pawns.forEach(function (prog, pi) {
        if (trackIndex(ci, prog) === idx) out.push({ colour: ci, pawn: pi });
      });
    });
    return out;
  }

  /* Legal pawn indexes for the player to move with the given roll. */
  function legalMoves(state, roll) {
    if (state.phase === 'over') return [];
    var p = state.players[state.turn];
    var moves = [];
    p.pawns.forEach(function (prog, pi) {
      if (prog === FINISH) return;
      if (prog === -1) { if (roll === 6) moves.push(pi); return; }
      if (prog + roll <= FINISH) moves.push(pi);
    });
    return moves;
  }

  function nextTurn(state) {
    do { state.turn = (state.turn + 1) % 4; }
    while (!state.players[state.turn].active);
  }

  function progressScore(player) {
    return player.pawns.reduce(function (sum, prog) {
      return sum + (prog === -1 ? 0 : prog + 1);
    }, 0);
  }
  function pawnsHome(player) {
    return player.pawns.filter(function (p) { return p === FINISH; }).length;
  }
  function computeRankings(state) {
    return state.players.map(function (p, i) { return i; })
      .filter(function (i) { return state.players[i].active; })
      .sort(function (a, b) {
        var pa = state.players[a], pb = state.players[b];
        return (pawnsHome(pb) - pawnsHome(pa)) ||
               (progressScore(pb) - progressScore(pa));
      });
  }

  /* Roll the die for the player to move. rng: () => [0,1).
     Returns {state, roll, moves, events}. If no pawn can move the
     turn passes (a six still grants another roll). */
  function rollDice(stateIn, rng) {
    if (stateIn.phase !== 'roll') throw new Error('It is not time to roll.');
    var state = clone(stateIn);
    var roll = 1 + Math.floor((rng || Math.random)() * 6);
    state.dice = roll; state.rollCount++;
    var moves = legalMoves(state, roll);
    var events = [{ type: 'roll', colour: state.turn, roll: roll }];
    if (moves.length === 0) {
      events.push({ type: 'no-move', colour: state.turn, roll: roll });
      state.dice = null;
      if (roll !== 6) nextTurn(state);
      state.phase = 'roll';
    } else {
      state.phase = 'move';
    }
    state.lastEvent = events[events.length - 1];
    return { state: state, roll: roll, moves: moves, events: events };
  }

  /* Move one pawn of the player to move by state.dice.
     Returns {state, events}; events describe enter/move/capture/
     finish-pawn/win/extra-roll so the UI can animate and announce. */
  function applyMove(stateIn, pawnIdx) {
    if (stateIn.phase !== 'move') throw new Error('It is not time to move.');
    var roll = stateIn.dice;
    if (legalMoves(stateIn, roll).indexOf(pawnIdx) === -1) {
      throw new Error('That pawn cannot move.');
    }
    var state = clone(stateIn);
    var colour = state.turn;
    var player = state.players[colour];
    var from = player.pawns[pawnIdx];
    var to = from === -1 ? 0 : from + roll;
    player.pawns[pawnIdx] = to;
    var events = [{
      type: from === -1 ? 'enter' : 'move',
      colour: colour, pawn: pawnIdx, from: from, to: to, roll: roll
    }];

    var idx = trackIndex(colour, to);
    if (idx !== null && !isSafeTrack(idx)) {
      var byColour = {};
      occupants(state, idx, colour).forEach(function (o) {
        (byColour[o.colour] = byColour[o.colour] || []).push(o.pawn);
      });
      Object.keys(byColour).forEach(function (c) {
        if (byColour[c].length === 1) { // a stack of 2+ is safe
          var victim = byColour[c][0];
          state.players[c].pawns[victim] = -1;
          events.push({ type: 'capture', colour: colour, pawn: pawnIdx,
                        victimColour: Number(c), victimPawn: victim });
        }
      });
    }
    if (to === FINISH) {
      events.push({ type: 'finish-pawn', colour: colour, pawn: pawnIdx,
                    home: pawnsHome(player) });
    }
    state.dice = null;
    if (pawnsHome(player) === PAWNS_PER_PLAYER) {
      state.phase = 'over'; state.winner = colour;
      state.rankings = computeRankings(state);
      events.push({ type: 'win', colour: colour });
    } else if (roll === 6) {
      state.phase = 'roll';
      events.push({ type: 'extra-roll', colour: colour });
    } else {
      nextTurn(state);
      state.phase = 'roll';
    }
    state.lastEvent = events[events.length - 1];
    return { state: state, events: events };
  }

  /* ---- computer player ------------------------------------------- */
  function dangerAt(state, colour, idx) {
    // An opponent 1..6 squares behind on the track could capture.
    if (idx === null || isSafeTrack(idx)) return false;
    for (var d = 1; d <= 6; d++) {
      var behind = (idx - d + TRACK_LENGTH) % TRACK_LENGTH;
      var occ = occupants(state, behind, colour);
      if (occ.length) return true;
    }
    return false;
  }

  function scoreMove(state, pawnIdx, roll, rand) {
    var colour = state.turn;
    var player = state.players[colour];
    var from = player.pawns[pawnIdx];
    var to = from === -1 ? 0 : from + roll;
    var score = (rand || Math.random)() * 4; // vary games a little
    if (from === -1) score += 60;                    // enter a pawn
    if (to === FINISH) score += 90;                  // finish a pawn
    else if (to >= HOME_START) score += 45;          // reach home column
    score += to * 0.35;                              // general progress
    var idx = trackIndex(colour, to);
    if (idx !== null) {
      if (isSafeTrack(idx)) score += 25;             // land on safety
      if (!isSafeTrack(idx)) {
        var byColour = {};
        occupants(state, idx, colour).forEach(function (o) {
          byColour[o.colour] = (byColour[o.colour] || 0) + 1;
        });
        Object.keys(byColour).forEach(function (c) {
          if (byColour[c] === 1) {
            score += 40 + state.players[c].pawns.reduce(function (m, p) {
              return Math.max(m, p);
            }, 0) * 0.2;                            // capture, prefer advanced victims
          }
        });
      }
      // Stacking with a friend makes both safe.
      var friends = player.pawns.filter(function (p, i) {
        return i !== pawnIdx && trackIndex(colour, p) === idx;
      }).length;
      if (friends) score += 18;
      if (dangerAt(state, colour, idx)) score -= 22; // avoid landing in danger
    }
    var fromIdx = trackIndex(colour, from);
    if (fromIdx !== null && dangerAt(state, colour, fromIdx)) score += 26; // escape
    return score;
  }

  /* Choose a pawn index for the player to move (phase 'move').
     rng optional, used only for tie-breaking jitter. */
  function chooseMove(state, rng) {
    var moves = legalMoves(state, state.dice);
    if (!moves.length) return null;
    var rand = rng || Math.random;
    var best = moves[0], bestScore = -Infinity;
    moves.forEach(function (pi) {
      var s = scoreMove(state, pi, state.dice, rand) + rand() * 2;
      if (s > bestScore) { bestScore = s; best = pi; }
    });
    return best;
  }

  var api = {
    TRACK_LENGTH: TRACK_LENGTH, HOME_START: HOME_START, FINISH: FINISH,
    PAWNS_PER_PLAYER: PAWNS_PER_PLAYER, START_INDEX: START_INDEX,
    SAFE_INDEX: SAFE_INDEX, COLOURS: COLOURS, SYMBOLS: SYMBOLS,
    DEFAULT_NAMES: DEFAULT_NAMES,
    makeRng: makeRng, createGame: createGame, legalMoves: legalMoves,
    rollDice: rollDice, applyMove: applyMove, chooseMove: chooseMove,
    trackIndex: trackIndex, isSafeTrack: isSafeTrack,
    pawnsHome: pawnsHome, progressScore: progressScore,
    computeRankings: computeRankings
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  global.NuTeSuparaRules = api;
})(typeof window !== 'undefined' ? window : globalThis);

const NuTeSuparaRules=module.exports;
/* Nu te supăra, frate! for fuxi.games: the rules and the computer player are Milo's, in nu-te-supara/rules.js, used without changes.
   This file keeps one game in an object that can be changed in place, as the server and the page expect:
   S.g is Milo's state, S.die the last roll, S.ev what the last step did, S.step counts the steps. Seats 0 to 3 are red, green, yellow and blue */
const NTS_PAGE=typeof NuTeSuparaRules!=='undefined',NR=NTS_PAGE?NuTeSuparaRules:module.require('../nu-te-supara/rules.js'); // not a plain require, so that the server bundle does not look for the file
const BOTS=['Mira','Otto','Nora','Leo'];
let rnd=Math.random;
// seats: four of 'human', 'computer' or 'off'
function newGame({seats=['human','human','human','human'],hand=1}={}){const g=NR.createGame(seats);return{g,phase:g.phase,hand,step:0,die:0,by:-1,ev:[],seats:seats.slice()}}
function nextHand(S){const n=newGame({seats:S.seats,hand:S.hand+1});return Object.assign(S,n)}
const sync=S=>{S.phase=S.g.phase;S.step++;return true};
function roll(S){if(S.g.phase!=='roll')return false;const by=S.g.turn,r=NR.rollDice(S.g,rnd);S.g=r.state;S.die=r.roll;S.by=by;S.ev=r.events;return sync(S)}
function move(S,p){if(S.g.phase!=='move'||!Number.isInteger(p)||!NR.legalMoves(S.g,S.g.dice).includes(p))return false;const r=NR.applyMove(S.g,p);S.g=r.state;S.ev=r.events;return sync(S)}
const choose=S=>S.g.phase==='move'?NR.chooseMove(S.g,rnd):-1;
// one step for the computer. Out of time (no level): the roll and the move together
function autoMove(S,level){if(S.g.phase==='over')return false;const t=S.g.turn;
  if(S.g.phase==='roll'){roll(S);if(level||S.g.phase!=='move'||S.g.turn!==t)return true}
  return S.g.phase==='move'&&move(S,choose(S))}
const legal=S=>S.g.phase==='move'?NR.legalMoves(S.g,S.g.dice):[];
const done=S=>S.g.phase==='over';
return{use:f=>{rnd=f},NAMES:BOTS,newGame,roll,move,autoMove};
})();
const COUNTING=9000;        // Cribbage: how long each counted hand stays on the table, unless everybody is ready sooner
const HOLD=3200;            // how long a finished trick (Cruce) or a roll that cannot be played (Backgammon) stays on the table
shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=crypto.getRandomValues(new Uint32Array(1))[0]%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
REMI.use(shuffle);CRUCE.use(shuffle);DOMI.use(shuffle);HEARTS.use(shuffle);CRIBB.use(shuffle);SEPT.use(shuffle);SPADE.use(shuffle);WHIST.use(shuffle);MACAO.use(shuffle);TABI.use(shuffle);RENTZ.use(shuffle);
for(const g of[CHECK,REVE,MORR,FIVE,GIN,NTS])g.use(()=>crypto.getRandomValues(new Uint32Array(1))[0]/2**32);
// fair dice: numbers that would make some sides more likely are thrown away
BACK.use(()=>{for(;;){const x=crypto.getRandomValues(new Uint8Array(1))[0];if(x<252)return 1+x%6}});

const okKey=k=>typeof k==='string'&&/^[a-z0-9]{16,40}$/.test(k);
const okGame=g=>['remi','cruce','dominoes','backgammon','hearts','cribbage','septica','checkers','spades','whist','canasta','macao','tabinet','rentz','reversi','nine-mens-morris','five-in-a-row','gin-rummy','nu-te-supara'].includes(g)?g:'classic';
const okMode=m=>m==='block'?m:'draw';
// Dominoes: the version; Backgammon: the points a match goes to; Checkers: how far kings move
const kindFor=(g,m)=>g==='backgammon'?([3,5].includes(m)?m:1):g==='checkers'?(m==='fly'?m:'short'):g==='nine-mens-morris'?(m==='short'?m:'fly'):g==='reversi'||g==='five-in-a-row'?'short':okMode(m);
const pair=g=>['dominoes','backgammon','cribbage','checkers','reversi','nine-mens-morris','five-in-a-row','gin-rummy'].includes(g); // always two players
const own=g=>g==='nu-te-supara'||g==='cruce'||g==='hearts'||g==='septica'||g==='spades'||g==='whist'||g==='rentz'||g==='canasta'||g==='macao'||g==='tabinet'||pair(g); // games with fixed seats, where free seats belong to the computer
const okTimer=t=>[30,45,60].includes(t)?t:30;
// seconds for the move that is due. After a missed turn nobody has to wait longer than 30 seconds for the same person
const limit=st=>{const p=st.players[st.cur],c=st.cr;return!st.lobby&&p&&p.strikes&&!(c&&(c.phase==='pass'||c.phase==='discard'))?Math.min(st.timer,30):st.timer};
const okDiff=d=>['easy','normal','hard'].includes(d)?d:'normal';
const cleanName=n=>String(n??'').replace(/[^\p{L}\p{N} .'_-]/gu,'').replace(/\s+/g,' ').trim().slice(0,16);
const okTiles=a=>Array.isArray(a)&&a.length<=106&&a.every(x=>Number.isInteger(x)&&x>=0&&x<TILES.length);
const isAuto=p=>p.bot||p.away;
const person=(key,name='')=>({key,name,bot:false,score:0,rack:[],melded:false});
function addBot(players,game){
  const name=(game==='cruce'?CRUCE.NAMES:game==='dominoes'?DOMI.NAMES:game==='backgammon'?BACK.NAMES:game==='hearts'?HEARTS.NAMES:game==='cribbage'?CRIBB.NAMES:game==='septica'?SEPT.NAMES:game==='checkers'?CHECK.NAMES:game==='spades'?SPADE.NAMES:game==='whist'?WHIST.NAMES:game==='rentz'?RENTZ.NAMES:game==='canasta'?CANA.NAMES:game==='macao'?MACAO.NAMES:game==='tabinet'?TABI.NAMES:game==='reversi'?REVE.NAMES:game==='five-in-a-row'?FIVE.NAMES:game==='gin-rummy'?GIN.NAMES:game==='nu-te-supara'?NTS.NAMES:game==='nine-mens-morris'?MORR.NAMES:game==='remi'?REMI.NAMES:BOTS).find(n=>!players.some(p=>p.bot&&p.name===n))||'Computer';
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
    this.st=newRoom({game,seats,target:game==='backgammon'?mode:game==='dominoes'?100:game==='hearts'?(o.quick?50:100):game==='cribbage'?(o.quick?61:121):game==='septica'?(o.quick?2:3):game==='spades'?(o.quick?250:500):game==='whist'?(o.quick?8:24):game==='rentz'?(o.quick?7:28):game==='canasta'?CANA.TARGET:game==='macao'?(o.quick?50:100):game==='gin-rummy'?100:game==='tabinet'?(o.quick?11:21):o.quick?6:11,mode,players,quick:!!o.quick,startBy:o.quick?Date.now()+5000:0});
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
    const st=this.st,c=st.cr,key=st.game==='dominoes'?'dm':st.game==='backgammon'?'bg':st.game==='hearts'?'ht':st.game==='cribbage'?'cb':st.game==='checkers'?'ck':st.game==='spades'?'sd':st.game==='whist'?'wh':st.game==='rentz'?'rz':st.game==='canasta'?'cn':st.game==='macao'?'mc':st.game==='tabinet'?'tb':st.game==='reversi'?'rv':st.game==='nine-mens-morris'?'ms':st.game==='five-in-a-row'?'fv':st.game==='gin-rummy'?'gn':st.game==='nu-te-supara'?'nt':'cr';
    return{t:'st',you:seat,now:Date.now(),quick:st.quick,s:{lobby:st.lobby,turnId:st.turnId,turnStart:st.turnStart,timer:limit(st),diff:st.diff,seats:st.seats,target:st.target,beat:!!st.beat,mode:st.mode,ready:st.ready||[],
      host:st.players.findIndex(p=>!p.bot),players:st.players.map(p=>({name:p.name,bot:p.bot,away:!!p.away,off:!p.bot&&!here.has(p.key)})),
      [key]:c?key==='bg'||key==='ck'||key==='rv'||key==='ms'||key==='fv'||key==='nt'?c:key==='sd'||key==='wh'||key==='rz'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length)}:key==='cb'?this.cribView(c,seat):key==='mc'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),deck:c.deck.length,pile:{n:c.pile.length,top:c.pile[c.pile.length-1]},drew:c.turn===seat?c.drew:-1}:key==='gn'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),stock:c.stock.length,drawnCard:c.turn===seat||c.drawnFrom==='discard'?c.drawnCard:null}:key==='tb'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),deck:c.deck.length,won:c.won.map(w=>w.length)}:key==='cn'?{...c,back:null,hands:c.hands.map((h,i)=>i===seat?h:h.length),stock:c.stock.length,pile:{n:c.pile.length,top:c.pile[c.pile.length-1]??null}}:key==='ht'?{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),sent:c.sent.map((x,i)=>i===seat?x:x&&true),gave:c.gave.map((x,i)=>i===seat?x:null),got:c.got.map((x,i)=>i===seat?x:null)}:{...c,hands:c.hands.map((h,i)=>i===seat?h:h.length),stock:c.stock.length}:null}};
  }
  // Cribbage: the crib and the other hand stay hidden until they are counted
  cribView(c,seat){const at=c.show?c.show.at:-1;return{...c,stock:c.stock.length,hands:c.hands.map((h,i)=>i===seat?h:h.length),crib:at>1?c.crib:c.crib.length,kept:c.kept.map((h,i)=>i===seat||!h||at>=(i===c.dealer?1:0)?h:h.length)}}
  // Hearts: everybody passes cards at the same time. The computer does so at once, for itself and for people who are away
  passAll(all){const st=this.st,c=st.cr;
    if(st.game==='cribbage'){if(c.phase!=='discard')return false;st.players.forEach((p,i)=>{if(c.phase==='discard'&&!c.sent[i]&&(all||isAuto(p)))CRIBB.discard(c,i,CRIBB.chooseDiscard(c,i,p.bot?st.diff:'normal'))});st.cur=c.turn;return c.phase!=='discard'}
    if(st.game!=='hearts'||c.phase!=='pass')return false;st.players.forEach((p,i)=>{if(c.phase==='pass'&&!c.sent[i]&&(all||isAuto(p)))HEARTS.pass(c,i,HEARTS.choosePass(c,i,p.bot?st.diff:'normal'))});st.cur=c.turn;return c.phase!=='pass'}
  cardStep(){const st=this.st,c=st.cr;if(st.game==='canasta'){st.cur=c.turn;st.over=/Over$/.test(c.phase);st.holdAt=0;st.turnId++;if(c.ev&&c.ev.k==='undo')st.undone=true;else if(!c.ev||!st.undone||c.phase!=='play'){st.turnStart=Date.now();if(c.phase!=='play')st.undone=false}return}if(st.game==='nu-te-supara'){st.cur=c.g.turn;st.over=c.g.phase==='over';st.holdAt=0;st.ready=[];st.turnId++;st.turnStart=Date.now();return}if(st.game==='gin-rummy'){st.cur=c.turn;st.over=c.phase==='handOver'||c.phase==='matchOver';st.holdAt=0;st.ready=[];st.turnId++;st.turnStart=Date.now();return}if(st.game==='macao'||st.game==='tabinet'){st.cur=c.turn;st.over=c.phase==='over';st.holdAt=0;st.ready=[];st.turnId++;st.turnStart=Date.now();return}this.passAll();st.ready=[];st.turnId++;st.turnStart=Date.now();const bg=st.game==='backgammon';st.cur=bg?BACK.actor(c):c.turn;st.over=c.phase==='over';if(st.game==='cribbage'){st.holdAt=c.phase==='show'?Date.now()+(this.env.FAST?1200:COUNTING):c.pause?Date.now()+(this.env.FAST?500:HOLD):0;return}st.holdAt=(bg?c.phase==='move'&&!BACK.steps(c).length:c.won>=0||c.phase==='passed')?Date.now()+HOLD:0}
  cardMove(p,level){const c=this.st.cr;
    if(this.st.game==='backgammon'){const i=BACK.actor(c);BACK.botAct(c,level);if(!level&&c.phase==='move'&&c.turn===i)BACK.botAct(c,'');return} // out of time: roll and move in one go
    if(this.st.game==='dominoes'){const i=c.turn;DOMI.autoMove(c,level||'normal');if(!level&&c.phase==='play'&&c.turn===i)DOMI.autoMove(c,'normal');return} // out of time: draw and play in one go
    if(this.st.game==='cribbage')return CRIBB.autoMove(c,level||'normal');
    if(this.st.game==='hearts')return HEARTS.autoMove(c,level||'normal');
    if(this.st.game==='checkers')return CHECK.autoMove(c,level||'normal');
    if(this.st.game==='reversi')return REVE.autoMove(c,level||'normal');
    if(this.st.game==='nine-mens-morris')return MORR.autoMove(c,level||'normal');
    if(this.st.game==='five-in-a-row')return FIVE.autoMove(c,level||'normal');
    if(this.st.game==='nu-te-supara')return NTS.autoMove(c,level); // out of time: no level, so the roll and the move at once
    if(this.st.game==='gin-rummy')return GIN.autoMove(c,level); // out of time: no level, so the whole turn at once
    if(this.st.game==='septica')return SEPT.autoMove(c,level||'normal');
    if(this.st.game==='spades')return SPADE.autoMove(c,level||'normal');
    if(this.st.game==='whist')return WHIST.autoMove(c,level||'normal');
    if(this.st.game==='rentz')return RENTZ.autoMove(c,level||'normal');
    if(this.st.game==='tabinet')return TABI.autoMove(c,level||'normal');
    if(this.st.game==='macao'){const i=c.turn;MACAO.autoMove(c,level||'normal');if(!level&&c.phase==='play'&&c.turn===i&&c.drew>=0)MACAO.autoMove(c,'normal');return} // out of time: draw, and play or keep the card, in one go
    if(this.st.game==='canasta')return CANA.autoMove(c,!level); // out of time: the turn is finished in one go
    if(c.phase==='bid')CRUCE.bid(c,level?CRUCE.chooseBid(c,level):0);else CRUCE.play(c,CRUCE.chooseCard(c,level||'normal'))}
  cardAlarm(now){
    const st=this.st,c=st.cr,p=st.players[st.cur];
    if(st.holdAt){
      if(now<st.holdAt-100)return this.save();
      st.game==='backgammon'?BACK.commit(c):st.game==='hearts'?HEARTS.collect(c):st.game==='septica'?SEPT.collect(c):st.game==='spades'?SPADE.collect(c):st.game==='whist'?WHIST.collect(c):st.game==='rentz'?RENTZ.collect(c):st.game==='cribbage'?this.count(c):c.phase==='passed'?CRUCE.nextHand(c):CRUCE.collect(c);this.cardStep();return this.save();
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
    else if(st.game==='rentz'){if(!c||c.result&&c.result.win>=0)st.cr=RENTZ.newGame({target:st.target});else RENTZ.nextHand(c)}
    else if(st.game==='canasta'){if(!c||c.phase==='matchOver')st.cr=CANA.newMatch();else CANA.newHand(c)}
    else if(st.game==='macao'){if(!c||c.result&&c.result.win>=0)st.cr=MACAO.newGame({players:st.seats,target:st.target});else MACAO.nextHand(c)}
    else if(st.game==='tabinet'){if(!c||c.result&&c.result.win>=0)st.cr=TABI.newGame({players:st.seats,target:st.target});else TABI.nextHand(c)}
    else if(st.game==='reversi'){if(!c)st.cr=REVE.newGame();else REVE.nextHand(c)}
    else if(st.game==='nu-te-supara')st.cr=NTS.newGame({hand:c?c.hand+1:1});
    else if(st.game==='gin-rummy'){if(!c||c.phase==='matchOver')st.cr=GIN.newGame({target:st.target});else GIN.nextHand(c)}
    else if(st.game==='five-in-a-row'){if(!c)st.cr=FIVE.newGame();else FIVE.nextHand(c)}
    else if(st.game==='nine-mens-morris'){if(!c)st.cr=MORR.newGame({fly:st.mode!=='short'});else MORR.nextHand(c)}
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
    if(st.game==='nu-te-supara')return now+1100+Math.random()*500;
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
      const dom=st.game==='dominoes',bg=st.game==='backgammon',ht=st.game==='hearts',cb=st.game==='cribbage',sp=st.game==='septica',ck=st.game==='checkers',rv=st.game==='reversi',ms=st.game==='nine-mens-morris',fv=st.game==='five-in-a-row',gn=st.game==='gin-rummy',nt=st.game==='nu-te-supara',mc=st.game==='macao',tb=st.game==='tabinet',cn=st.game==='canasta',wh=st.game==='whist',rz=st.game==='rentz',sd=st.game==='spades'||wh,c=st.cr,no=why=>this.send(ws,{...this.view(i,this.present()),no:why});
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
      if(nt&&(m.t==='roll'||m.t==='move')){
        if(!mine)return no('late');
        if(!(m.t==='roll'?NTS.roll(c):NTS.move(c,m.p)))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(gn&&(m.t==='draw'||m.t==='discard')){
        if(!mine)return no('late');
        if(!(m.t==='draw'?GIN.draw(c,m.from):GIN.discard(c,m.c,!!m.knock)))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(fv&&m.t==='move'){
        if(!mine)return no('late');
        if(!FIVE.play(c,m.m))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if((rv||ms)&&m.t==='move'){
        if(!mine)return no('late');
        if(rv?!REVE.play(c,m.m):!Array.isArray(m.m)||m.m.length!==3||!MORR.play(c,m.m))return no('bad');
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
      if(rz&&(m.t==='pick'||m.t==='card')){
        if(!mine||st.holdAt)return no('late');
        if(m.t==='pick'?!Number.isInteger(m.k)||!RENTZ.pick(c,m.k):!Number.isInteger(m.c)||!RENTZ.play(c,m.c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(sd&&(m.t==='bid'||m.t==='card')){
        if(!mine||st.holdAt)return no('late');
        const G=wh?WHIST:SPADE;if(m.t==='bid'?!G.bid(c,m.b):!Number.isInteger(m.c)||!G.play(c,m.c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(cn&&['draw','take','meld','discard','undo'].includes(m.t)){
        if(!mine)return no('late');
        const ok=m.t==='draw'?CANA.drawStock(c,i):m.t==='take'?CANA.takePile(c,i):m.t==='undo'?CANA.undo(c,i):m.t==='discard'?Number.isInteger(m.c)&&CANA.discard(c,i,m.c):
          Array.isArray(m.ids)&&m.ids.length>0&&m.ids.length<=108&&m.ids.every(Number.isInteger)&&new Set(m.ids).size===m.ids.length&&(m.r==null||Number.isInteger(m.r)&&m.r>=4&&m.r<=14)&&CANA.meld(c,i,m.ids,m.r);
        if(!ok||!ok.ok)return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(mc&&(m.t==='card'||m.t==='draw'||m.t==='keep')){
        if(!mine)return no('late');
        if(m.t==='card'&&!Number.isInteger(m.c)||!MACAO.act(c,{t:m.t,c:m.c,s:m.s??null}))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(tb&&m.t==='card'){
        if(!mine)return no('late');
        if(!Number.isInteger(m.c)||!Array.isArray(m.x)||m.x.length>48||!m.x.every(Number.isInteger)||!TABI.play(c,m.c,m.x))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(!dom&&!bg&&!ht&&!cb&&!sp&&!ck&&!sd&&!cn&&!rz&&!mc&&!tb&&!rv&&!ms&&!fv&&!gn&&!nt&&(m.t==='bid'||m.t==='card')){
        if(!mine||st.holdAt)return no('late');
        if(m.t==='bid'?!Number.isInteger(m.b)||!CRUCE.bid(c,m.b):!Number.isInteger(m.c)||!CRUCE.play(c,m.c))return no('bad');
        p.strikes=0;this.cardStep();return this.save();
      }
      if(m.t==='back'&&p.away){p.away=false;p.strikes=0;if(st.cur===i&&!st.holdAt)st.turnStart=now;return this.save()}
      if(m.t==='next'&&st.over&&m.round===(cn?c.handNo:c.hand))return this.deal();
      if(!st.lobby||st.quick)return;
      if(m.t==='name'){p.name=cleanName(m.name);return this.save()}
      if(!host)return;
      if(m.t==='opt'){
        st.timer=okTimer(m.timer??st.timer);st.diff=okDiff(m.diff??st.diff);if(nt)return this.save();if(ck||rv||ms||fv){if(m.mode!=null)st.mode=kindFor(st.game,m.mode);return this.save()}if((bg?[1,3,5]:dom?[50,100,150]:ht?[50,100]:cb?[61,121]:sp?[2,3,5]:gn?[100,200]:mc?[50,100,200]:tb?[11,21,51]:cn?[CANA.TARGET]:wh?[8,24]:rz?[7,28]:sd?[250,500]:[6,11,21]).includes(m.target))st.target=m.target;if(bg||ht||cb||sd||cn||rz||gn)return this.save();if(dom){if(m.mode!=null)st.mode=okMode(m.mode);return this.save()}
        if(m.beat!=null)st.beat=!!m.beat;
        const folk=st.players.filter(p=>!p.bot);
        if((m.seats===2||m.seats===4)&&m.seats!==st.seats&&folk.length<=m.seats){
          st.seats=m.seats;if(m.seats===2)st.players=folk;else if(folk.length===2)st.players=[folk[0],addBot(folk,st.game),folk[1]];
          while(st.players.length<m.seats)st.players.push(addBot(st.players,st.game));
        }
        return this.save();
      }
      if(m.t==='swap'&&!mc&&!dom&&!bg&&!ht&&!cb&&!ck&&!rv&&!ms&&!fv&&!gn&&!nt&&st.seats===4){st.players.splice(1,0,st.players.pop());return this.save()} // the other three move one seat on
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
const POLL=['solitaire','spades','reversi','morris','checkers','macao','tabinet','five','chess','spider','mancala']; // Checkers, Spades, Macao, Tabinet, Reversi, Nine Men's Morris, Solitaire and Five in a Row have been built; pages opened earlier may still send them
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

// pages: Cloudflare serves every file that exists before this code runs, so only the misses arrive here.
// An address with capitals or without its last slash is sent on (301) to the page it means; anything else gets the page "not found".
const MOVED={'/daily':'/tessera/daily/','/daily/':'/tessera/daily/'};
async function sitePage(req,env,url){
  if(req.method!=='GET'&&req.method!=='HEAD')return env.ASSETS.fetch(req);
  const go=p=>new Response(null,{status:301,headers:{location:p+url.search,'cache-control':'public, max-age=3600'}});
  if(MOVED[url.pathname])return go(MOVED[url.pathname]);
  const r=await env.ASSETS.fetch(req);if(r.status!==404)return r;
  let p=url.pathname.toLowerCase().replace(/\/{2,}/g,'/');if(!/\.[a-z0-9]+$/.test(p)&&!p.endsWith('/'))p+='/';
  if(p!==url.pathname){if(MOVED[p])return go(MOVED[p]);const t=await env.ASSETS.fetch(new Request(url.origin+p,{method:'HEAD'}));if(t.status===200)return go(p)}
  let nf=await env.ASSETS.fetch(new Request(url.origin+'/404'));if(nf.status!==200)nf=await env.ASSETS.fetch(new Request(url.origin+'/404.html'));
  return new Response(req.method==='HEAD'?null:nf.body,{status:404,headers:{'content-type':'text/html; charset=utf-8','cache-control':'no-store','x-content-type-options':'nosniff','referrer-policy':'strict-origin-when-cross-origin'}});
}
export default{
  async fetch(req,env){
    const url=new URL(req.url),say=(o,status=200)=>Response.json(o,{status,headers:{'cache-control':'no-store'}});
    if(!url.pathname.startsWith('/api/'))return sitePage(req,env,url);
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
      if(!okKey(b.key)||![2,3,4].includes(b.seats)||['cruce','septica','macao','tabinet'].includes(okGame(b.game))&&b.seats===3||['hearts','spades','whist','rentz','canasta','nu-te-supara'].includes(okGame(b.game))&&b.seats!==4||pair(okGame(b.game))&&b.seats!==2)return say({error:'bad request'},400);
      return say({code:await env.LOBBY.get(env.LOBBY.idFromName('main'))
        .find(b.key,b.seats,b.game,b.mode,typeof b.tag==='string'?b.tag.slice(0,16):'')});
    }
    return say({error:'not found'},404);
  }
};
