import fs from'node:fs';
const E0=process.env,I=E0.MAKEFUN_INPUT_DIR??'/input',O=E0.MAKEFUN_OUTPUT_DIR??'/output',Z=null,Y=!0,X=!1;
const{min:mn,max:mx,trunc:tr,floor:fl,pow:pw}=Math,ia=Array.isArray,E=e=>({e}),ie=v=>!!v?.e,L=x=>x.length,iF=isFinite;
const T=v=>(typeof v)[0],iN=v=>T(v)==='n',iS=v=>T(v)==='s',iB=v=>T(v)==='b';
const[EV,EU,EA,ER,ED,EN,EC]='#VALUE!,#NUM!,#N/A,#REF!,#DIV/0!,#NAME?,#CIRC!'.split(',').map(E);
const U=s=>s.toUpperCase(),lc=s=>s.toLowerCase(),rk=(c,r)=>String.fromCharCode(65+c)+r,N=v=>iF(v)?(v===0?0:v):EU;
const pr=r=>{const m=/^\$?([A-Z])\$?([1-9]\d{0,2})$/i.exec(r);return m&&+m[2]<=999?[U(m[1]).charCodeAt(0)-65,+m[2]]:Z};
const rg=(a,b)=>{const c0=mn(a[0],b[0]),c1=mx(a[0],b[0]),r0=mn(a[1],b[1]),r1=mx(a[1],b[1]),cs=[];for(let r=r0;r<=r1;r++)for(let c=c0;c<=c1;c++)cs.push(rk(c,r));return cs.w=c1-c0+1,cs.h=r1-r0+1,cs};
const ck=(v,f)=>{if(ie(v))throw v;if(ia(v))throw EV;return f()};
const tn=v=>ck(v,()=>{if(iN(v))return v;if(iB(v))return+v;if(v===Z)return 0;const s=v.trim(),m=/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?(%?)$/.exec(s);if(!m)throw EV;const n=+(m[1]?s.slice(0,-1):s);if(!iF(n))throw EV;return m[1]?n/100:n});
const ti=v=>tr(tn(v)),tt=v=>ck(v,()=>iS(v)?v:v===Z?'':iB(v)?(v?'TRUE':'FALSE'):v===0?'0':''+ +v.toPrecision(15));
const tb=v=>ck(v,()=>{if(iB(v))return v;if(iN(v))return v!==0;if(v===Z)return X;const l=lc(v);if(l==='true')return Y;if(l==='false')return X;throw EV});
function cmp(a,b){if(a===b)return 0;if(a===Z)a=iN(b)?0:iS(b)?'':X;if(b===Z)b=iN(a)?0:iS(a)?'':X;const o=v=>iN(v)?0:iS(v)?1:2,ox=o(a),oy=o(b);if(ox!==oy)return ox-oy;if(!ox)return a<b?-1:1;if(ox===2)return+a-+b;const x=lc(a),y=lc(b);return x<y?-1:x>y?1:0}
const tok=s=>[...s.matchAll(/"((?:""|[^"])*)"|(<>|<=|>=|[=<>+\-*/^%&(),:])|(\d+(?:\.\d*)?|\.\d+)|([$A-Z_][$A-Z0-9_]*)/gi)].map(m=>m[1]!=Z?['s',m[1].replace(/""/g,'"')]:m[2]?['(),:'.includes(m[2])?m[2]:'o',m[2]]:m[3]?['n',m[3]]:['i',m[4]]);
function rf(ts){const rs=[];for(let i=0;i<L(ts);i++){if(ts[i][0]!=='i'||ts[i+1]?.[0]==='(')continue;const a=pr(ts[i][1]);if(!a)continue;if(ts[i+1]?.[0]===':'&&ts[i+2]?.[0]==='i'){const b=pr(ts[i+2][1]);if(b){rs.push(...rg(a,b));i+=2;continue}}rs.push(rk(a[0],a[1]))}return rs}
const lkp=(v,c,t)=>{let b=-1,i=0;for(const x of c){if(x!==Z&&!ie(x)&&T(x)===T(v)){const d=cmp(x,v);if(!t&&!d)return i;if(t>0&&d>0||t<0&&d<0)break;if(t)b=i}i++}return b};
const G=f=>{try{return f()}catch(e){if(ie(e))return e;throw e}};
function solve(raw){const fm={},ord=[],sv={};for(const ln of raw.split(/\r?\n/)){if(!ln)continue;const t=ln.indexOf('\t'),ref=ln.slice(0,t),ct=ln.slice(t+1),p=pr(ref),k=p?rk(p[0],p[1]):ref;if(ct[0]==='='){fm[k]=tok(ct.slice(1));ord.push(k)}else sv[k]=ct[0]==="'"?ct.slice(1):ct==='TRUE'?Y:ct==='FALSE'?X:/^-?\d+(?:\.\d+)?$/.test(ct)?(+ct===0?0:+ct):ct}
const S=()=>new Set(),cr=S(),im={},lm={},os=S(),st=[];let ix=0;
function scc(v){im[v]=lm[v]=ix++;st.push(v);os.add(v);for(const w of rf(fm[v]))if(w in fm){if(w===v)cr.add(v);if(!(w in im)){scc(w);lm[v]=mn(lm[v],lm[w])}else if(os.has(w))lm[v]=mn(lm[v],im[w])}if(lm[v]===im[v]){const cp=[];for(let w;w!==v;cp.push(w))os.delete(w=st.pop());if(L(cp)>1)cp.forEach(c=>cr.add(c))}}
for(const k of ord)if(!(k in im))scc(k);
const mm={},gc=k=>cr.has(k)?EC:k in mm?mm[k]:k in sv?sv[k]:k in fm?(mm[k]=ev(fm[k])):Z;
function ev(ts){let p=0;const pk=()=>ts[p],nx=()=>ts[p++],K=()=>pk()?.[0],V=()=>pk()?.[1];
const lop=(f,ops,fn)=>{let l=f();while(K()==='o'&&ops.includes(V())){const op=nx()[1],r=f();l=ie(l)?l:ie(r)?r:G(()=>fn(op,l,r))}return l};
const ln0=(f,ops,fn)=>lop(f,ops,(o,l,r)=>fn(o,tn(l),tn(r)));
const pC=()=>lop(pK,['=','<>','<','>','<=','>='],(o,l,r)=>{if(ia(l)||ia(r))return EV;const c=cmp(l,r);return{'=':!c,'<>':!!c,'<':c<0,'>':c>0,'<=':c<=0,'>=':c>=0}[o]});
const pK=()=>lop(pA,['&'],(_,l,r)=>tt(l)+tt(r)),pA=()=>ln0(pM,['+','-'],(o,a,b)=>N(o==='+'?a+b:a-b)),pM=()=>ln0(pP,['*','/'],(o,a,b)=>o==='/'&&!b?ED:N(o==='*'?a*b:a/b)),pP=()=>ln0(pPc,['^'],(_,a,b)=>!a&&!b?EU:!a&&b<0?ED:N(pw(a,b)));
const pPc=()=>{let v=pSg();while(K()==='o'&&V()==='%'){nx();v=G(()=>N(tn(v)/100))}return v},pSg=()=>K()==='o'&&(V()==='-'||V()==='+')?(nx()[1]==='+'?pSg():G(()=>N(-tn(pSg())))):pPr();
function pPr(){const[tk,tv]=nx();if(tk==='n')return N(+tv);if(tk==='s')return tv;if(tk==='('){const v=pC();nx();return v}
if(tk==='i'){if(K()==='('){nx();const nm=U(tv);if(nm==='IF'){const a=[[],[],[]];let j=0,d=0;while(p<L(ts)){const q=nx();if(q[0]==='(')d++;else if(q[0]===')'){if(!d--)break}else if(q[0]===','&&!d){j++;continue}a[j]?.push(q)}if(!L(a[0])||!L(a[1]))return EV;const cv=G(()=>tb(ev(a[0])));return ie(cv)?cv:cv?ev(a[1]):L(a[2])?ev(a[2]):X}const as=[];if(K()!==')')while(1){as.push(pC());if(K()===',')nx();else break}nx();return G(()=>F[nm]?F[nm](as):EN)}
const u=U(tv);if(u==='TRUE'||u==='FALSE')return u==='TRUE';const a=pr(tv);if(!a)return EN;if(K()===':'&&ts[p+1]?.[0]==='i'){const b=pr(ts[p+1][1]);if(b){p+=2;const cs=rg(a,b),r=cs.map(gc);return r.w=cs.w,r.h=cs.h,r}}return gc(rk(a[0],a[1]))}return EV}
return pC()}
const ar=(a,lo,hi=99)=>{if(L(a)<lo||L(a)>hi)throw EV},lv=(v,r)=>{if(ie(v))return v;if(v===Z)return EA;if(ia(v)||!ia(r))return EV};
const agg=(m,a)=>{ar(a,1);let s=0,c=0,lo=1/0,hi=-1/0;for(const x of a)for(const y of ia(x)?x:[x])if(ie(y))return y;else if(!ia(x)||iN(y)){const n=ia(x)?y:tn(y);s+=n;c++;lo=mn(lo,n);hi=mx(hi,n)}return m?m-1?m-2?c?N(hi):0:c?N(lo):0:c?N(s/c):ED:N(s)};
const dtP=(m,a)=>{ar(a,1,1);const r=fl(tn(a[0]));if(r<61||r>2958465)return EU;const d=new Date((r-25569)*864e5);return m?m-1?d.getUTCDate():d.getUTCMonth()+1:d.getUTCFullYear()};
const lr=(a,r)=>{ar(a,1,2);const s=tt(a[0]),k=L(a)===2?ti(a[1]):1;return k<0?EV:r?(k?s.slice(-k):''):s.slice(0,k)};
const F={COUNT:a=>(ar(a,1),a.reduce((c,x)=>ia(x)?c+L(x.filter(iN)):c+(iN(x)||iB(x)||(iS(x)&&!ie(G(()=>tn(x))))?1:0),0)),
CONCAT:a=>(ar(a,1),a.flatMap(x=>ia(x)?x:[x]).map(tt).join('')),LEN:a=>(ar(a,1,1),L(tt(a[0]))),LEFT:a=>lr(a,0),RIGHT:a=>lr(a,1),
DATE:a=>{ar(a,3,3);const[y,m,d]=a.map(ti);if(y<1900||y>9999)return EU;const r=fl(Date.UTC(y,m-1,d)/864e5)+25569;return r<61||r>2958465?EU:r},
INDEX:a=>{ar(a,2,3);const t=a[0];if(!ia(t))return EV;let[r,c=1]=a.slice(1).map(ti);if(L(a)===2&&t.h===1&&t.w>1){c=r;r=1}return r<1||c<1?EV:r>t.h||c>t.w?ER:t[(r-1)*t.w+c-1]},
MATCH:a=>{ar(a,2,3);const[v,r]=a,e=lv(v,r);if(e)return e;if(r.w>1&&r.h>1)return EA;const h=lkp(v,r,L(a)===3?Math.sign(ti(a[2])):1);return h<0?EA:h+1},
VLOOKUP:a=>{ar(a,3,4);const[v,t]=a,e=lv(v,t);if(e)return e;const c=ti(a[2]),ap=L(a)===4?tb(a[3]):Y;if(c<1)return EV;if(c>t.w)return ER;const h=lkp(v,t.filter((_,i)=>!(i%t.w)),ap?1:0);return h<0?EA:t[h*t.w+c-1]}};
'SUM,AVERAGE,MIN,MAX,YEAR,MONTH,DAY'.split(',').forEach((k,i)=>F[k]=a=>i<4?agg(i,a):dtP(i-4,a));
return ord.map(k=>{const v=gc(k);return`${k}\t${v===Z?'0':iN(v)?''+v:iS(v)?JSON.stringify(v):iB(v)?(v?'TRUE':'FALSE'):v.e}`}).join('\n')+(L(ord)?'\n':'')}
for(const id of fs.readdirSync(I).sort()){const d=O+'/'+id;fs.mkdirSync(d,{recursive:Y,mode:493});fs.writeFileSync(d+'/values.txt',solve(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')),{mode:420})}