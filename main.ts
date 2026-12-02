import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const E=c=>({e:c}),isE=v=>v!==null&&typeof v==='object';
const DV=E('#DIV/0!'),VL=E('#VALUE!'),RF=E('#REF!'),NM=E('#NAME?'),NA=E('#N/A'),NU=E('#NUM!'),CI=E('#CIRC!');
const K=(c,r)=>String.fromCharCode(65+c)+r,fin=n=>Number.isFinite(n)?n:NU;
const NR=/^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?%?$/;
function tN(v){if(isE(v))return v;if(typeof v==='number')return v;if(typeof v==='boolean')return v?1:0;if(v===null)return 0;const s=v.trim();if(!NR.test(s))return VL;const p=s.endsWith('%'),n=parseFloat(p?s.slice(0,-1):s);return p?n/100:n}
function tT(v){if(typeof v==='string')return v;if(v===null)return'';if(typeof v==='boolean')return v?'TRUE':'FALSE';return String(Number(v.toPrecision(15)))}
function tB(v){if(isE(v))return v;if(typeof v==='boolean')return v;if(typeof v==='number')return v!==0;if(v===null)return false;const u=v.toUpperCase();return u==='TRUE'?true:u==='FALSE'?false:VL}
function tI(v){const n=tN(v);return isE(n)?n:Math.trunc(n)}
function dfc(y,m,d){y-=m<=2?1:0;const e=Math.floor(y/400),o=y-e*400;return e*146097+o*365+Math.floor(o/4)-Math.floor(o/100)+Math.floor((153*(m+(m>2?-3:9))+2)/5)+d-1-719468}
function cfd(z){z+=719468;const e=Math.floor(z/146097),o=z-e*146097,y=Math.floor((o-Math.floor(o/1460)+Math.floor(o/36524)-Math.floor(o/146096))/365),d=o-(365*y+Math.floor(y/4)-Math.floor(y/100)),p=Math.floor((5*d+2)/153),m=p+(p<10?3:-9);return[y+e*400+(m<=2?1:0),m,d-Math.floor((153*p+2)/5)+1]}
function parse(s){let i=0;const n=s.length,ws=()=>{while(s[i]===' ')i++},pk=()=>{ws();return s[i]};
function bin(f,ops){let l=f();for(;;){ws();const op=ops.find(o=>s.startsWith(o,i));if(!op)return l;i+=op.length;l=['o',op,l,f()]}}
const cmp=()=>bin(cat,['<=','>=','<>','=','<','>']),cat=()=>bin(add,['&']),add=()=>bin(mul,['+','-']),mul=()=>bin(pow,['*','/']),pow=()=>bin(sgn,['^']);
function sgn(){const c=pk();if(c==='-'||c==='+'){i++;return['u',c,sgn()]}let v=prim();while(pk()==='%'){i++;v=['p',v]}return v}
function word(){ws();const a=i;while(i<n&&/[A-Za-z0-9$]/.test(s[i]))i++;return s.slice(a,i)}
function refOf(w){const m=/^\$?([A-Za-z])\$?(\d+)$/.exec(w);return m?[m[1].toUpperCase().charCodeAt(0)-65,+m[2]]:null}
function prim(){const c=pk();
if(c==='('){i++;const v=cmp();ws();i++;return v}
if(c==='"'){i++;let t='';while(i<n){if(s[i]==='"'){if(s[i+1]==='"'){t+='"';i+=2}else{i++;break}}else t+=s[i++]}return['s',t]}
if(c>='0'&&c<='9'){const a=i;while(i<n&&/[0-9.]/.test(s[i]))i++;return['n',parseFloat(s.slice(a,i))]}
const w=word(),r=refOf(w);
if(r){if(pk()===':'){i++;const q=refOf(word());return['g',Math.min(r[0],q[0]),Math.min(r[1],q[1]),Math.max(r[0],q[0]),Math.max(r[1],q[1])]}return['r',r[0],r[1]]}
const u=w.toUpperCase();if(u==='TRUE')return['b',true];if(u==='FALSE')return['b',false];
if(pk()==='('){i++;const a=[];if(pk()!==')'){a.push(cmp());while(pk()===','){i++;a.push(cmp())}}ws();i++;return['f',u,a]}
return['x']}
return cmp()}
function deps(a,F,o){const t=a[0];
if(t==='r'){const k=K(a[1],a[2]);if(F.has(k))o.add(k)}
else if(t==='g'){for(let r=a[2];r<=a[4];r++)for(let c=a[1];c<=a[3];c++){const k=K(c,r);if(F.has(k))o.add(k)}}
else if(t==='o'){deps(a[2],F,o);deps(a[3],F,o)}
else if(t==='u')deps(a[2],F,o);else if(t==='p')deps(a[1],F,o);
else if(t==='f')for(const x of a[2])deps(x,F,o)}
function solve(text){const cells=new Map(),order=[];
for(const line of text.split('\n')){const t=line.indexOf('\t');if(t<0)continue;const ref=line.slice(0,t),c=line.slice(t+1);
if(c[0]==='='){cells.set(ref,{a:parse(c.slice(1))});order.push(ref)}
else if(c[0]==="'")cells.set(ref,{v:c.slice(1)});
else if(c==='TRUE')cells.set(ref,{v:true});else if(c==='FALSE')cells.set(ref,{v:false});
else cells.set(ref,{v:/^-?\d+(\.\d+)?$/.test(c)?parseFloat(c):c})}
const F=new Set(order),G=new Map();
for(const ref of order){const s=new Set();deps(cells.get(ref).a,F,s);G.set(ref,s)}
const cyc=new Set();
for(const ref of order){const seen=new Set(),st=[...G.get(ref)];while(st.length){const x=st.pop();if(x===ref){cyc.add(ref);break}if(seen.has(x))continue;seen.add(x);for(const y of G.get(x)??[])st.push(y)}}
const memo=new Map();
function cell(ref){const c=cells.get(ref);if(!c)return null;if(!c.a)return c.v;if(cyc.has(ref))return CI;if(memo.has(ref))return memo.get(ref);let v;try{v=ev(c.a)}catch{v=VL}memo.set(ref,v);return v}
const isR=a=>a[0]==='r'||a[0]==='g';
function dims(a){return a[0]==='r'?{c:a[1],r:a[2],w:1,h:1}:{c:a[1],r:a[2],w:a[3]-a[1]+1,h:a[4]-a[2]+1}}
function rVals(a){const d=dims(a),o=[];for(let r=0;r<d.h;r++)for(let c=0;c<d.w;c++)o.push(cell(K(d.c+c,d.r+r)));return o}
function cV(a,b){if(a===null&&b===null)return 0;
if(a===null)a=typeof b==='number'?0:typeof b==='string'?'':false;
if(b===null)b=typeof a==='number'?0:typeof a==='string'?'':false;
const rk=v=>typeof v==='number'?0:typeof v==='string'?1:2,ra=rk(a),rb=rk(b);
if(ra!==rb)return ra<rb?-1:1;
if(typeof a==='number')return a<b?-1:a>b?1:0;
if(typeof a==='string'){const x=a.toLowerCase(),y=b.toLowerCase();return x<y?-1:x>y?1:0}
return a===b?0:a?1:-1}
function look(v,list,ty){let best=-1;for(let i=0;i<list.length;i++){const cv=list[i];if(cv===null||isE(cv)||typeof cv!==typeof v)continue;const c=cV(cv,v);
if(ty===0){if(c===0)return i}else if(ty===1){if(c<=0)best=i;else break}else{if(c>=0)best=i;else break}}return best}
function ev(a){const t=a[0];
if(t==='n'||t==='s'||t==='b')return a[1];
if(t==='x')return NM;if(t==='r')return cell(K(a[1],a[2]));if(t==='g')return VL;
if(t==='p'){const v=ev(a[1]);if(isE(v))return v;const n=tN(v);return isE(n)?n:fin(n/100)}
if(t==='u'){const v=ev(a[2]);if(isE(v)||a[1]==='+')return v;const n=tN(v);return isE(n)?n:fin(n===0?0:-n)}
if(t==='o'){const op=a[1],l=ev(a[2]);if(isE(l))return l;const r=ev(a[3]);if(isE(r))return r;
if(op==='&')return tT(l)+tT(r);
if('=<>'.includes(op[0])){const c=cV(l,r);return op==='='?c===0:op==='<>'?c!==0:op==='<'?c<0:op==='>'?c>0:op==='<='?c<=0:c>=0}
const x=tN(l);if(isE(x))return x;const y=tN(r);if(isE(y))return y;
if(op==='+')return fin(x+y);if(op==='-')return fin(x-y);if(op==='*')return fin(x*y);
if(op==='/')return y===0?DV:fin(x/y);
if(x===0&&y===0)return NU;if(x===0&&y<0)return DV;return fin(Math.pow(x,y))}
return call(a[1],a[2])}
function call(nm,args){const k=args.length;
if(nm==='SUM'||nm==='AVERAGE'||nm==='MIN'||nm==='MAX'){if(k<1)return VL;const ns=[];
for(const a of args){if(isR(a)){for(const v of rVals(a)){if(isE(v))return v;if(typeof v==='number')ns.push(v)}}
else{const v=ev(a);if(isE(v))return v;const n=tN(v);if(isE(n))return n;ns.push(n)}}
if(nm==='MIN')return ns.length?Math.min(...ns):0;if(nm==='MAX')return ns.length?Math.max(...ns):0;
let s=0;for(const n of ns)s+=n;if(!Number.isFinite(s))return NU;return nm==='SUM'?s:ns.length?s/ns.length:DV}
if(nm==='COUNT'){if(k<1)return VL;let c=0;
for(const a of args){if(isR(a)){for(const v of rVals(a))if(typeof v==='number')c++}
else{const v=ev(a);if(typeof v==='number'||typeof v==='boolean')c++;else if(typeof v==='string'&&!isE(tN(v)))c++}}
return c}
if(nm==='IF'){if(k<2||k>3)return VL;const c=ev(args[0]);if(isE(c))return c;const b=tB(c);if(isE(b))return b;return b?ev(args[1]):k===3?ev(args[2]):false}
if(nm==='CONCAT'){if(k<1)return VL;let o='';
for(const a of args){if(isR(a)){for(const v of rVals(a)){if(isE(v))return v;o+=tT(v)}}else{const v=ev(a);if(isE(v))return v;o+=tT(v)}}
return o}
if(nm==='LEFT'||nm==='RIGHT'){if(k<1||k>2)return VL;const t=ev(args[0]);if(isE(t))return t;const s=tT(t);let n=1;
if(k===2){const v=ev(args[1]);if(isE(v))return v;n=tI(v);if(isE(n))return n}
if(n<0)return VL;return nm==='LEFT'?s.slice(0,n):s.slice(Math.max(0,s.length-n))}
if(nm==='LEN'){if(k!==1)return VL;const t=ev(args[0]);return isE(t)?t:tT(t).length}
if(nm==='DATE'){if(k!==3)return VL;const p=[];
for(const a of args){const v=ev(a);if(isE(v))return v;const n=tI(v);if(isE(n))return n;p.push(n)}
if(p[0]<1900||p[0]>9999)return NU;const tm=p[0]*12+p[1]-1,yy=Math.floor(tm/12),se=dfc(yy,tm-yy*12+1,1)+p[2]-1+25569;
return se<61||se>2958465?NU:se}
if(nm==='YEAR'||nm==='MONTH'||nm==='DAY'){if(k!==1)return VL;const v=ev(args[0]);if(isE(v))return v;const n=tN(v);if(isE(n))return n;const s=Math.floor(n);if(s<61||s>2958465)return NU;const d=cfd(s-25569);return nm==='YEAR'?d[0]:nm==='MONTH'?d[1]:d[2]}
if(nm==='VLOOKUP'){if(k<3||k>4)return VL;const v=ev(args[0]);if(isE(v))return v;if(v===null)return NA;if(!isR(args[1]))return VL;
const cv=ev(args[2]);if(isE(cv))return cv;const col=tI(cv);if(isE(col))return col;let ap=true;
if(k===4){const av=ev(args[3]);if(isE(av))return av;ap=tB(av);if(isE(ap))return ap}
if(col<1)return VL;const d=dims(args[1]);if(col>d.w)return RF;const list=[];
for(let r=0;r<d.h;r++)list.push(cell(K(d.c,d.r+r)));
const ix=look(v,list,ap?1:0);return ix<0?NA:cell(K(d.c+col-1,d.r+ix))}
if(nm==='INDEX'){if(k<2||k>3)return VL;if(!isR(args[0]))return VL;const d=dims(args[0]);
const rv=ev(args[1]);if(isE(rv))return rv;const x=tI(rv);if(isE(x))return x;let row,col;
if(k===3){const cv=ev(args[2]);if(isE(cv))return cv;col=tI(cv);if(isE(col))return col;row=x}
else if(d.h===1&&d.w>1){row=1;col=x}else{row=x;col=1}
if(row<1||col<1)return VL;if(row>d.h||col>d.w)return RF;return cell(K(d.c+col-1,d.r+row-1))}
if(nm==='MATCH'){if(k<2||k>3)return VL;const v=ev(args[0]);if(isE(v))return v;if(v===null)return NA;if(!isR(args[1]))return VL;let ty=1;
if(k===3){const tv=ev(args[2]);if(isE(tv))return tv;const t=tI(tv);if(isE(t))return t;ty=t>0?1:t<0?-1:0}
const d=dims(args[1]);if(d.h>1&&d.w>1)return NA;const ix=look(v,rVals(args[1]),ty);return ix<0?NA:ix+1}
return NM}
const fmt=v=>isE(v)?v.e:v===null?'0':typeof v==='boolean'?v?'TRUE':'FALSE':typeof v==='number'?Number.isFinite(v)?String(v):'#NUM!':JSON.stringify(v);
return order.map(r=>r+'\t'+fmt(cell(r))+'\n').join('')}
for(const id of readdirSync(IN).sort()){mkdirSync(join(OUT,id),{recursive:true});writeFileSync(join(OUT,id,'values.txt'),solve(readFileSync(join(IN,id,'workbook.txt'),'utf8')))}
