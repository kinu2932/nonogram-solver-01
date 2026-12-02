// Nonogram solver: exact line DP propagation + worklist probing + DFS search.
// Input: /input/<id>/puzzle.txt ("W H", row clues, column clues; empty clue "0").
// Output: /output/<id>/solution.txt, '#' filled / '.' empty, one line per row.
// Deterministic: fixed iteration order, seeded PRNG, work budgets (probe/node caps),
// no clock, no randomness from the environment. Two runs write identical bytes.
import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const U=0,E=1,F=2;
const SZ=71*37;
const sA=new Uint8Array(SZ),sB=new Uint8Array(SZ),sS=new Uint8Array(SZ);
const sOut=new Int8Array(70);
// Exact line analysis. Fills sA/sB/sS; 1 if the line has a valid placement.
// sA[i][b]: first i cells hold first b blocks, cell i-1 empty (or i==0).
// sB[i][b]: first i cells hold first b blocks, block b-1 ends at i-1.
// sS[p][b]: cells p.. hold blocks b.., cell p-1 empty (or p==0).
function an(c,k,n,m){
  const W=m+1,N=(n+1)*W;
  sA.fill(0,0,N);sB.fill(0,0,N);sS.fill(0,0,N);
  const plc=(i,b)=>{if(i+c[b]>n)return 0;for(let j=0;j<c[b];j++)if(k[i+j]===E)return 0;return 1};
  sA[0]=1;
  for(let i=0;i<n;i++)for(let b=0;b<=m;b++){
    if(sA[i*W+b]){
      if(k[i]!==F)sA[(i+1)*W+b]=1;
      if(b<m&&plc(i,b))sB[(i+c[b])*W+b+1]=1;
    }
    if(sB[i*W+b]&&k[i]!==F)sA[(i+1)*W+b]=1;
  }
  if(!sA[n*W+m]&&!sB[n*W+m])return 0;
  sS[n*W+m]=1;
  for(let p=n-1;p>=0;p--)for(let b=0;b<=m;b++){
    let v=0;
    if(k[p]!==F&&sS[(p+1)*W+b])v=1;
    if(b<m&&plc(p,b)){
      const q=p+c[b];
      if(q===n){if(b+1===m)v=1}else if(k[q]!==F&&sS[(q+1)*W+b+1])v=1;
    }
    sS[p*W+b]=v;
  }
  return 1;
}
// Forced cells of a line into sOut; 0 on contradiction.
function forced(c,k,n,m){
  if(!an(c,k,n,m))return 0;
  const W=m+1;
  const sok=(p,b)=>p===n?b===m:(k[p]!==F&&sS[(p+1)*W+b]);
  const plc=(i,b)=>{if(i+c[b]>n)return 0;for(let j=0;j<c[b];j++)if(k[i+j]===E)return 0;return 1};
  for(let i=0;i<n;i++){
    let fp=0,ep=0;
    for(let b=0;b<m;b++){
      const lo=i-c[b]+1>0?i-c[b]+1:0,hi=i<n-c[b]?i:n-c[b];
      for(let s=lo;s<=hi;s++)
        if(sA[s*W+b]&&plc(s,b)&&sok(s+c[b],b+1)){fp=1;break}
      if(fp)break;
    }
    if(k[i]!==F)for(let b=0;b<=m;b++)
      if((sA[i*W+b]||sB[i*W+b])&&sS[(i+1)*W+b]){ep=1;break}
    if(!fp&&!ep)return 0;
    sOut[i]=fp&&!ep?F:ep&&!fp?E:U;
  }
  return 1;
}
// Propagate with a work queue (row i -> i, col j -> H+j). chg (Uint8Array H+W,
// optional) is set for every line that changes a cell. 0 on contradiction.
function prop(g,W,H,R,C,q,dr,dc,chg){
  const kr=new Int8Array(70);
  while(q.length){
    const id=q.pop();
    if(id<H){
      for(let x=0;x<W;x++)kr[x]=g[id*W+x];
      if(!forced(R[id],kr,W,R[id].length))return 0;
      for(let x=0;x<W;x++){
        const f=sOut[x];
        if(f!==U&&f!==kr[x]){g[id*W+x]=f;if(chg){chg[id]=1;chg[H+x]=1}if(!dc[x]){dc[x]=1;q.push(H+x)}}
      }
      dr[id]=0;
    }else{
      const j=id-H;
      for(let y=0;y<H;y++)kr[y]=g[y*W+j];
      if(!forced(C[j],kr,H,C[j].length))return 0;
      for(let y=0;y<H;y++){
        const f=sOut[y];
        if(f!==U&&f!==kr[y]){g[y*W+j]=f;if(chg){chg[y]=1;chg[H+j]=1}if(!dr[y]){dr[y]=1;q.push(y)}}
      }
      dc[j]=0;
    }
  }
  return 1;
}
function solved(g){for(let i=0;i<g.length;i++)if(g[i]===U)return 0;return 1}
function seedAll(W,H){
  const q=[],dr=new Uint8Array(H),dc=new Uint8Array(W);
  for(let i=0;i<H;i++){dr[i]=1;q.push(i)}
  for(let j=0;j<W;j++){dc[j]=1;q.push(H+j)}
  return[q,dr,dc];
}
function seedCell(W,H,y,x){
  const q=[],dr=new Uint8Array(H),dc=new Uint8Array(W);
  dr[y]=1;q.push(y);dc[x]=1;q.push(H+x);
  return[q,dr,dc];
}
// Work budgets (deterministic): probes cap the total probing work, nodes cap DFS.
let probes=0,PROBE_CAP=150000,PP_CAP=30000;
let prng=987654321;
function prnd(){prng|=0;prng=prng+0x6D2B79F5|0;let t=Math.imul(prng^prng>>>15,1|prng);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}
// Probe one cell (both values). Returns 0 no force, 1 force F, 2 force E,
// 3 both contradict, 4 solved (out.solved), 5 probe budget exhausted.
function probeCell(g,W,H,R,C,ci,out){
  const y=(ci/W)|0,x=ci%W;
  let cF=0,cE=0;
  for(const v of[F,E]){
    if(probes>=PROBE_CAP||probes>=PP_CAP)return 5;
    probes++;
    const g2=g.slice();g2[ci]=v;
    const[q,dr,dc]=seedCell(W,H,y,x);
    if(!prop(g2,W,H,R,C,q,dr,dc)){if(v===F)cF=1;else cE=1}
    else if(solved(g2)){out.solved=g2;return 4}
  }
  if(cF&&cE)return 3;
  if(cF)return 2;
  if(cE)return 1;
  return 0;
}
// Worklist probing to fixpoint, starting from seed cells. Returns 0
// contradiction, 1 stalled/ok, 2 solved. chgScr is a scratch Uint8Array(H+W).
function probeFix(g,W,H,R,C,seeds,chgScr){
  const N=W*H,inQ=new Uint8Array(N),q=[];
  for(const i of seeds)if(g[i]===U&&!inQ[i]){inQ[i]=1;q.push(i)}
  let head=0;
  const out={};
  while(head<q.length){
    const ci=q[head++];inQ[ci]=0;
    if(g[ci]!==U)continue;
    const r=probeCell(g,W,H,R,C,ci,out);
    if(r===4){g.set(out.solved);return 2}
    if(r===3)return 0;
    if(r===5)return 1;
    if(r===1||r===2){
      const v=r===1?F:E,y=(ci/W)|0,x=ci%W;
      g[ci]=v;
      chgScr.fill(0);
      const[qq,dr,dc]=seedCell(W,H,y,x);
      if(!prop(g,W,H,R,C,qq,dr,dc,chgScr))return 0;
      if(solved(g))return 2;
      for(let i=0;i<H;i++)if(chgScr[i])for(let x2=0;x2<W;x2++){const j=i*W+x2;if(g[j]===U&&!inQ[j]){inQ[j]=1;q.push(j)}}
      for(let j=0;j<W;j++)if(chgScr[H+j])for(let y2=0;y2<H;y2++){const j2=y2*W+j;if(g[j2]===U&&!inQ[j2]){inQ[j2]=1;q.push(j2)}}
    }
  }
  return 1;
}
// Pick a branching cell by impact sampling (seeded). Returns cell index,
// or -1 none, -2 dead, -3 forced (out.forced=[ci,v]).
function chooseBranch(g,W,H,R,C,out){
  const unk=[];
  for(let i=0;i<g.length;i++)if(g[i]===U)unk.push(i);
  if(!unk.length)return -1;
  let best=-1,bestSc=-1;
  const trials=unk.length<40?unk.length:40;
  for(let t=0;t<trials;t++){
    const ci=unk[(prnd()*unk.length)|0],y=(ci/W)|0,x=ci%W;
    let impF=0,impE=0,cF=0,cE=0;
    for(const v of[F,E]){
      if(probes>=PROBE_CAP||probes>=PP_CAP)break;
      probes++;
      const g2=g.slice();g2[ci]=v;
      const[q,dr,dc]=seedCell(W,H,y,x);
      if(!prop(g2,W,H,R,C,q,dr,dc)){if(v===F)cF=1;else cE=1}
      else{let nf=0;for(let i=0;i<g2.length;i++)if(g[i]===U&&g2[i]!==U)nf++;if(v===F)impF=nf;else impE=nf}
    }
    if(cF&&cE)return -2;
    if(cF){out.forced=[ci,E];return -3}
    if(cE){out.forced=[ci,F];return -3}
    const sc=impF<impE?impF:impE;
    if(sc>bestSc){bestSc=sc;best=ci}
  }
  return best;
}
function solveOne(W,H,R,C){
  const g=new Int8Array(W*H);
  let nodes=0;
  const chgScr=new Uint8Array(H+W);
  const NODE_CAP=150;
  const seedCellsFrom=(gr,chg)=>{
    const s=[];
    for(let i=0;i<H;i++)if(chg[i])for(let x=0;x<W;x++){const j=i*W+x;if(gr[j]===U)s.push(j)}
    for(let j=0;j<W;j++)if(chg[H+j])for(let y=0;y<H;y++){const j2=y*W+j;if(gr[j2]===U)s.push(j2)}
    return s;
  };
  const search=(gg,seeds,depth)=>{
    if(++nodes>NODE_CAP)return null;
    if(probes>=PROBE_CAP||probes>=PP_CAP)return null;
    const pf=probeFix(gg,W,H,R,C,seeds,chgScr);
    if(pf===0)return null;
    if(pf===2||solved(gg))return gg;
    const out={};
    const b=chooseBranch(gg,W,H,R,C,out);
    if(b===-2)return null;
    if(b===-3){
      const[ci,v]=out.forced;
      gg[ci]=v;
      const y=(ci/W)|0,x=ci%W;
      chgScr.fill(0);
      const[q,dr,dc]=seedCell(W,H,y,x);
      if(!prop(gg,W,H,R,C,q,dr,dc,chgScr))return null;
      if(solved(gg))return gg;
      return search(gg,seedCellsFrom(gg,chgScr),depth);
    }
    if(b<0)return null;
    const y=(b/W)|0,x=b%W;
    for(const v of[F,E]){
      const g2=gg.slice();g2[b]=v;
      chgScr.fill(0);
      const[q,dr,dc]=seedCell(W,H,y,x);
      if(prop(g2,W,H,R,C,q,dr,dc,chgScr)){
        const r=search(g2,seedCellsFrom(g2,chgScr),depth+1);
        if(r)return r;
      }
    }
    return null;
  };
  const[q,dr,dc]=seedAll(W,H);
  if(!prop(g,W,H,R,C,q,dr,dc))return g;
  if(solved(g))return g;
  const seeds=[];
  for(let i=0;i<g.length;i++)if(g[i]===U)seeds.push(i);
  const r=search(g,seeds,0);
  return r||g;
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input';
const O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(I).sort()){
  const ls=readFileSync(join(I,id,'puzzle.txt'),'utf8').trim().split('\n');
  const[W,H]=ls[0].split(' ').map(Number);
  const parse=s=>s==='0'?[]:s.split(' ').map(Number);
  const R=[],C=[];
  for(let i=0;i<H;i++)R.push(parse(ls[1+i]));
  for(let j=0;j<W;j++)C.push(parse(ls[1+H+j]));
  // per-puzzle probe budget: PP_CAP is a global counter cap, so re-arm it per puzzle
  PP_CAP=probes+30000;
  const g=solveOne(W,H,R,C);
  const rows=[];
  for(let y=0;y<H;y++){
    let s='';
    for(let x=0;x<W;x++)s+=g[y*W+x]===F?'#':'.';
    rows.push(s);
  }
  mkdirSync(join(O,id),{recursive:true});
  writeFileSync(join(O,id,'solution.txt'),rows.join('\n')+'\n');
}
