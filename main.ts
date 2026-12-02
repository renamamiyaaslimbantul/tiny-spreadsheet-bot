import fs from'node:fs';
const E0=process.env,I=E0.MAKEFUN_INPUT_DIR??'/input',O=E0.MAKEFUN_OUTPUT_DIR??'/output';
const{min:mn,max:mx,trunc:tr,floor:fl,pow:pw}=Math,ia=Array.isArray,E=e=>({e}),ie=v=>!!v?.e;
const T=v=>typeof v,iN=v=>T(v)==='number',iS=v=>T(v)==='string',iB=v=>T(v)==='boolean';
const[EV,EU,EA,ER,ED,EN,EC]='#VALUE!,#NUM!,#N/A,#REF!,#DIV/0!,#NAME?,#CIRC!'.split(',').map(E);
const pr=r=>{const m=/^\$?([A-Z])\$?([1-9]\d{0,2})$/i.exec(r);return m&&+m[2]<=999?[U(m[1]).charCodeAt(0)-65,+m[2]]:null};
const rk=(c,r)=>String.fromCharCode(65+c)+r,N=v=>isFinite(v)?(v===0?0:v):EU;
const U=s=>s.toUpperCase(),lc=s=>s.toLowerCase(),ti=v=>tr(tn(v)),ck=(v,f)=>{if(ie(v))throw v;if(ia(v))throw EV;return f()};
const tn=v=>ck(v,()=>{if(iN(v))return v;if(iB(v))return+v;if(v===null)return 0;const s=v.trim();if(!/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?%?$/.test(s))throw EV;const p=s.endsWith('%'),n=+(p?s.slice(0,-1):s);if(!isFinite(n))throw EV;return p?n/100:n});
const tt=v=>ck(v,()=>iS(v)?v:v===null?'':iB(v)?(v?'TRUE':'FALSE'):v===0?'0':String(+v.toPrecision(15)));
const tb=v=>ck(v,()=>{if(iB(v))return v;if(iN(v))return v!==0;if(v===null)return false;const l=lc(v);if(l==='true')return true;if(l==='false')return false;throw EV});
function cmp(a,b){if(a===null&&b===null)return 0;if(a===null)a=iN(b)?0:iS(b)?'':false;if(b===null)b=iN(a)?0:iS(a)?'':false;const o=v=>iN(v)?0:iS(v)?1:2,ox=o(a),oy=o(b);if(ox!==oy)return ox-oy;if(ox===0)return a<b?-1:a>b?1:0;if(ox===2)return+a-+b;const x=lc(a),y=lc(b);return x<y?-1:x>y?1:0}
const tok=s=>[...s.matchAll(/"((?:""|[^"])*)"|(<>|<=|>=|[=<>+\-*/^%&(),:])|(\d+(?:\.\d*)?|\.\d+)|([$A-Z_][$A-Z0-9_]*)/gi)].map(m=>m[1]!==undefined?{k:'s',v:m[1].replace(/""/g,'"')}:m[2]?{k:'(),:'.includes(m[2])?m[2]:'o',v:m[2]}:m[3]?{k:'n',v:m[3]}:{k:'i',v:m[4]});
function rf(ts){const rs=[];for(let i=0;i<ts.length;i++){if(ts[i].k!=='i'||ts[i+1]?.k==='(')continue;const a=pr(ts[i].v);if(!a)continue;if(ts[i+1]?.k===':'&&ts[i+2]?.k==='i'){const b=pr(ts[i+2].v);if(b){for(let r=mn(a[1],b[1]);r<=mx(a[1],b[1]);r++)for(let c=mn(a[0],b[0]);c<=mx(a[0],b[0]);c++)rs.push(rk(c,r));i+=2;continue}}rs.push(rk(a[0],a[1]))}return rs}
const lkp=(v,c,t)=>{let b=-1,i=0;for(const x of c){if(x!==null&&!ie(x)&&T(x)===T(v)){const d=cmp(x,v);if(!t){if(!d)return i}else if(t>0){if(d>0)break;b=i}else{if(d<0)break;b=i}}i++}return b};
const G=f=>{try{return f()}catch(e){if(ie(e))return e;throw e}},U=s=>s.toUpperCase();
function solve(raw){
const fm={},ord=[],sv={};
for(const ln of raw.split(/\r?\n/)){
if(!ln)continue;const t=ln.indexOf('\t'),ref=ln.slice(0,t),ct=ln.slice(t+1),p=pr(ref),k=p?rk(p[0],p[1]):ref;
if(ct[0]==='='){fm[k]=tok(ct.slice(1));ord.push(k)}else sv[k]=ct[0]==="'"?ct.slice(1):ct==='TRUE'||ct==='FALSE'?ct==='TRUE':/^-?\d+(?:\.\d+)?$/.test(ct)?(+ct===0?0:+ct):ct;
}
const cr=new Set(),im={},lm={},os=new Set(),st=[];let ix=0;
function scc(v){
im[v]=lm[v]=ix++;st.push(v);os.add(v);
for(const w of rf(fm[v])){if(!(w in fm))continue;if(w===v)cr.add(v);if(!(w in im)){scc(w);lm[v]=mn(lm[v],lm[w])}else if(os.has(w))lm[v]=mn(lm[v],im[w])}
if(lm[v]===im[v]){const cp=[];while(1){const w=st.pop();os.delete(w);cp.push(w);if(w===v)break}if(cp.length>1)for(const c of cp)cr.add(c)}
}
for(const k of ord)if(!(k in im))scc(k);
const mm={},gc=k=>cr.has(k)?EC:k in mm?mm[k]:k in sv?sv[k]:k in fm?(mm[k]=ev(fm[k])):null;
function ev(ts){
let p=0;const pk=()=>ts[p],nx=()=>ts[p++],K=()=>pk()?.k,V=()=>pk()?.v;
const lop=(f,ops,fn)=>{let l=f();while(K()==='o'&&ops.includes(V())){const op=nx().v,r=f();l=ie(l)?l:ie(r)?r:G(()=>fn(op,l,r))}return l};
const ln0=(f,ops,fn)=>lop(f,ops,(o,l,r)=>fn(o,tn(l),tn(r)));
const pC=()=>lop(pK,['=','<>','<','>','<=','>='],(o,l,r)=>{if(ia(l)||ia(r))return EV;const c=cmp(l,r);return o==='='?!c:o==='<>'?!!c:o==='<'?c<0:o==='>'?c>0:o==='<='?c<=0:c>=0});
const pK=()=>lop(pA,['&'],(_,l,r)=>tt(l)+tt(r));
const pA=()=>ln0(pM,['+','-'],(o,a,b)=>N(o==='+'?a+b:a-b));
const pM=()=>ln0(pP,['*','/'],(o,a,b)=>o==='/'&&!b?ED:N(o==='*'?a*b:a/b));
const pP=()=>ln0(pPc,['^'],(_,a,b)=>!a&&!b?EU:!a&&b<0?ED:N(pw(a,b)));
const pPc=()=>{let v=pSg();while(K()==='o'&&V()==='%'){nx();v=G(()=>N(tn(v)/100))}return v};
const pSg=()=>K()==='o'&&(V()==='-'||V()==='+')?(nx().v==='+'?pSg():G(()=>N(-tn(pSg())))):pPr();
function pPr(){
const t=nx();if(t.k==='n')return N(+t.v);if(t.k==='s')return t.v;if(t.k==='('){const v=pC();nx();return v}
if(t.k==='i'){
if(K()==='('){
nx();const nm=U(t.v);
if(nm==='IF'){const a=[[],[],[]];let j=0,d=0;while(p<ts.length){const tk=nx();if(tk.k==='(')d++;else if(tk.k===')'){if(!d--)break}else if(tk.k===','&&!d){j++;continue}a[j]?.push(tk)}if(!a[0].length||!a[1].length)return EV;const cv=G(()=>tb(ev(a[0])));return ie(cv)?cv:cv?ev(a[1]):a[2].length?ev(a[2]):false}
const as=[];if(K()!==')')while(1){as.push(pC());if(K()===',')nx();else break}
nx();return G(()=>F[nm]?F[nm](as):EN);
}
const u=U(t.v);if(u==='TRUE')return true;if(u==='FALSE')return false;
const a=pr(t.v);if(!a)return EN;
if(K()===':'&&ts[p+1]?.k==='i'){const b=pr(ts[p+1].v);if(b){p+=2;const c0=mn(a[0],b[0]),c1=mx(a[0],b[0]),r0=mn(a[1],b[1]),r1=mx(a[1],b[1]),cs=[];for(let r=r0;r<=r1;r++)for(let c=c0;c<=c1;c++)cs.push(gc(rk(c,r)));return Object.assign(cs,{w:c1-c0+1,h:r1-r0+1})}}
return gc(rk(a[0],a[1]));
}
return EV;
}
return pC();
}
const ar=(a,lo,hi=lo)=>{if(a.length<lo||a.length>hi)throw EV};
const lv=(v,r)=>{if(ie(v))return v;if(v===null)return EA;if(ia(v)||!ia(r))return EV};
const agg=(m,a)=>{ar(a,1,99);let s=0,c=0,lo=Infinity,hi=-Infinity;for(const x of a)if(ia(x)){for(const y of x){if(ie(y))return y;if(iN(y)){s+=y;c++;lo=mn(lo,y);hi=mx(hi,y)}}}else{const n=tn(x);s+=n;c++;lo=mn(lo,n);hi=mx(hi,n)}return m===0?N(s):m===1?(c?N(s/c):ED):m===2?(c?N(lo):0):(c?N(hi):0)};
const dtP=(m,a)=>{ar(a,1);const r=fl(tn(a[0]));if(r<61||r>2958465)return EU;const d=new Date((r-25569)*864e5);return m===0?d.getUTCFullYear():m===1?d.getUTCMonth()+1:d.getUTCDate()};
const lr=(a,r)=>{ar(a,1,2);const s=tt(a[0]),k=a.length===2?ti(a[1]):1;return k<0?EV:r?(k?s.slice(-k):''):s.slice(0,k)};
const F={COUNT:a=>(ar(a,1,99),a.reduce((c,x)=>ia(x)?c+x.filter(iN).length:c+(iN(x)||iB(x)||(iS(x)&&!ie(G(()=>tn(x))))?1:0),0)),
CONCAT:a=>(ar(a,1,99),a.flatMap(x=>ia(x)?x:[x]).map(tt).join('')),LEN:a=>(ar(a,1),tt(a[0]).length),LEFT:a=>lr(a,0),RIGHT:a=>lr(a,1),
DATE:a=>{ar(a,3);const[y,m,d]=a.map(ti);if(y<1900||y>9999)return EU;const r=fl(Date.UTC(y,m-1,d)/864e5)+25569;return r<61||r>2958465?EU:r},
INDEX:a=>{ar(a,2,3);const t=a[0];if(!ia(t))return EV;let[r,c=1]=a.slice(1).map(ti);if(a.length===2&&t.h===1&&t.w>1){c=r;r=1}return r<1||c<1?EV:r>t.h||c>t.w?ER:t[(r-1)*t.w+c-1]},
MATCH:a=>{ar(a,2,3);const[v,r]=a,e=lv(v,r);if(e)return e;if(r.w>1&&r.h>1)return EA;const h=lkp(v,r,a.length===3?Math.sign(ti(a[2])):1);return h<0?EA:h+1},
VLOOKUP:a=>{ar(a,3,4);const[v,t]=a,e=lv(v,t);if(e)return e;const c=ti(a[2]),ap=a.length===4?tb(a[3]):true;if(c<1)return EV;if(c>t.w)return ER;const h=lkp(v,t.filter((_,i)=>!(i%t.w)),ap?1:0);return h<0?EA:t[h*t.w+c-1]}};
['SUM','AVERAGE','MIN','MAX','YEAR','MONTH','DAY'].forEach((k,i)=>F[k]=a=>i<4?agg(i,a):dtP(i-4,a));
  return ord.map(k=>{const v=gc(k);return`${k}\t${v===null?'0':iN(v)?(v===0?'0':String(v)):iS(v)?JSON.stringify(v):iB(v)?(v?'TRUE':'FALSE'):v.e}`}).join('\n')+(ord.length?'\n':'');
}
for(const id of fs.readdirSync(I).sort()){const d=O+'/'+id;fs.mkdirSync(d,{recursive:true,mode:0o755});fs.writeFileSync(d+'/values.txt',solve(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')),{mode:0o644})}
