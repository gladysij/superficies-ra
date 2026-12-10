"use strict";
/* Código común de las páginas de realidad aumentada */
/* ---------- Matemática: coordenadas (x, y, z) con z hacia arriba ---------- */
const TAU = 2*Math.PI;
const v = s => `<i>${s}</i>`, c2 = s => `<i>${s}</i><sup>2</sup>`;
const X2=c2('x'), Y2=c2('y'), Z2=c2('z');
const num = t => { t = Math.round(t*100)/100; return (t<0?'−':'')+Math.abs(t).toString().replace('.',','); };
const mas = t => { t = Math.round(t*100)/100; return t===0 ? '' : (t<0?' − ':' + ')+num(Math.abs(t)); };

/* ---------- Geometría ---------- */
const resta=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]], cruz=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const punto=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2], largo=a=>Math.hypot(...a);
const unit=a=>{const l=largo(a);return l<1e-9?[0,0,1]:a.map(t=>t/l);};

function malla(s) {
  const P=[], N=[], T=[], unico=new Map();
  for (const q of s.parches) {
    const ind=[], nb=q.cierra?q.nb:q.nb+1;
    for (let i=0;i<=q.na;i++) for (let j=0;j<nb;j++) {
      const p=q.f(q.a[0]+(q.a[1]-q.a[0])*i/q.na, q.b[0]+(q.b[1]-q.b[0])*j/q.nb);
      const key=p.map(t=>(Math.round(t*1e6)+0)||0).join();
      if (!unico.has(key)) { unico.set(key,P.length); P.push(p); N.push(unit(s.grad(p))); }
      ind.push(unico.get(key));
    }
    const id=(i,j)=>ind[i*nb+(q.cierra?j%nb:j)];
    for (let i=0;i<q.na;i++) for (let j=0;j<q.nb;j++)
      for (const t of [[id(i,j),id(i+1,j),id(i+1,j+1)],[id(i,j),id(i+1,j+1),id(i,j+1)]]) {
        const n=cruz(resta(P[t[1]],P[t[0]]),resta(P[t[2]],P[t[0]]));
        if (largo(n)<1e-10) continue;
        const m=[0,1,2].map(d=>N[t[0]][d]+N[t[1]][d]+N[t[2]][d]);
        T.push(punto(n,m)<0?[t[0],t[2],t[1]]:t);
      }
  }
  return {P,N,T};
}

/* Curva donde la malla corta al plano coordenada[eje] = k */
function seccion(m, eje, k) { const s=k>0?-1:1, a=corta(m,eje,k+s*1.7e-5); return a.length?a:corta(m,eje,k-s*1.7e-5); }
function corta(m, eje, k) {
  const pts=new Map(), vec=new Map();
  const cruce=(a,b)=>{
    const da=m.P[a][eje]-k, db=m.P[b][eje]-k;
    if ((da<0)===(db<0)) return null;
    const key=a<b?a*1e6+b:b*1e6+a;
    if (!pts.has(key)) { const t=da/(da-db); pts.set(key,[0,1,2].map(d=>m.P[a][d]+t*(m.P[b][d]-m.P[a][d]))); vec.set(key,[]); }
    return key;
  };
  for (const t of m.T) {
    const e=[cruce(t[0],t[1]),cruce(t[1],t[2]),cruce(t[2],t[0])].filter(x=>x!==null);
    if (e.length===2) { vec.get(e[0]).push(e[1]); vec.get(e[1]).push(e[0]); }
  }
  const visto=new Set(), curvas=[];
  const recorre=ini=>{
    const c=[]; let act=ini;
    while (act!==undefined) { visto.add(act); c.push(pts.get(act)); act=vec.get(act).find(x=>!visto.has(x)); }
    return c;
  };
  for (const [key,w] of vec) if (w.length===1 && !visto.has(key)) curvas.push({pts:recorre(key),cerrada:false});
  for (const key of vec.keys()) if (!visto.has(key)) curvas.push({pts:recorre(key),cerrada:true});
  return curvas;
}

/* Parte de la malla que queda con signo*(coordenada[eje] - k) <= 0 */
function recorta(m, eje, k, signo) {
  const P=[...m.P], N=[...m.N], T=[], d=m.P.map(p=>signo*(p[eje]-k));
  for (const t of m.T) {
    const pol=[];
    for (let i=0;i<3;i++) {
      const a=t[i], b=t[(i+1)%3];
      if (d[a]<=0) pol.push(a);
      if ((d[a]<=0)!==(d[b]<=0)) { const w=d[a]/(d[a]-d[b]), mez=(u,z)=>u.map((x,j)=>x+w*(z[j]-x)); P.push(mez(m.P[a],m.P[b])); N.push(unit(mez(m.N[a],m.N[b]))); pol.push(P.length-1); }
    }
    for (let i=1;i+1<pol.length;i++) T.push([pol[0],pol[i],pol[i+1]]);
  }
  return {P,N,T};
}

function pieza(color, textura) { return {pos:[],nor:[],uv:[],idx:[],color,textura}; }

/* Tubo a lo largo de una curva plana; b es la normal de su plano */
function tubo(g, pts, cerrada, r, b, lados=8) {
  const q=[]; for (const p of pts) if (!q.length || largo(resta(p,q[q.length-1]))>r*.9) q.push(p);
  if (cerrada && q.length>2 && largo(resta(q[0],q[q.length-1]))<r*.9) q.pop();
  if (q.length<2 || q.every(p=>largo(resta(p,q[0]))<1.5*r)) { cono(g,q[0].map((t,d)=>t+(d===2?3*r:0)),[0,0,1],3*r,3*r); cono(g,q[0].map((t,d)=>t-(d===2?3*r:0)),[0,0,-1],3*r,3*r); return; }
  const n=q.length, base=g.pos.length; cerrada = cerrada && n>2;
  for (let i=0;i<n;i++) {
    const t=unit(resta(q[cerrada?(i+1)%n:Math.min(i+1,n-1)], q[cerrada?(i-1+n)%n:Math.max(i-1,0)]));
    const w=unit(cruz(b,t));
    for (let j=0;j<lados;j++) { const a=TAU*j/lados, d=[0,1,2].map(e=>Math.cos(a)*w[e]+Math.sin(a)*b[e]); g.nor.push(d); g.pos.push(d.map((e,f)=>q[i][f]+r*e)); }
  }
  for (let i=0;i<(cerrada?n:n-1);i++) for (let j=0;j<lados;j++) {
    const A=base+i*lados+j, B=base+i*lados+(j+1)%lados, C=base+((i+1)%n)*lados+j, D=base+((i+1)%n)*lados+(j+1)%lados;
    g.idx.push(A,B,C, B,D,C);
  }
}

function cono(g, punta, dir, alto, r) {
  const aux=Math.abs(dir[2])>.9?[1,0,0]:[0,0,1], u=unit(cruz(dir,aux)), w=cruz(dir,u), base=resta(punta,dir.map(t=>t*alto)), L=14;
  for (let j=0;j<L;j++) {
    const P=a=>[0,1,2].map(d=>base[d]+r*(Math.cos(a)*u[d]+Math.sin(a)*w[d]));
    const a=TAU*j/L, b=TAU*(j+1)/L, i=g.pos.length;
    for (const [p,q] of [[punta,(a+b)/2],[P(a),a],[P(b),b]]) { g.pos.push(p); g.nor.push(unit([0,1,2].map(d=>alto*(Math.cos(q)*u[d]+Math.sin(q)*w[d])+r*dir[d]))); }
    for (const p of [base,P(b),P(a)]) { g.pos.push(p); g.nor.push(dir.map(t=>-t)); }
    g.idx.push(i,i+1,i+2,i+3,i+4,i+5);
  }
}

const LETRAS={0:[[[-.5,-.7],[.5,.7]],[[-.5,.7],[.5,-.7]]],1:[[[-.5,.7],[0,0]],[[.5,.7],[0,0]],[[0,0],[0,-.7]]],2:[[[-.5,.7],[.5,.7],[-.5,-.7],[.5,-.7]]]};
function letra(g, eje, p, alto, r, vista) {
  /* vista: plano que se mira de frente (0, 1, 2) o -1 en perspectiva */
  const der=vista===0?[0,1,0]:vista>0?[1,0,0]:eje===2?[.35,.94,0]:[-.66,.75,0], arr=vista===2?[0,1,0]:vista>=0?[0,0,1]:[-.53,-.46,.714], n=unit(cruz(der,arr));
  for (const t of LETRAS[eje]) tubo(g, t.map(([a,b])=>[0,1,2].map(d=>p[d]+alto*(a*der[d]+b*arr[d]))), false, r, n, 6);
}

/* ---------- Armar el modelo 3D (formato GLB) ---------- */
let pngDegradado=null;
function degradado() {
  if (pngDegradado) return pngDegradado;
  const c=document.createElement('canvas'); c.width=4; c.height=256;
  const x=c.getContext('2d'), g=x.createLinearGradient(0,0,0,256);
  g.addColorStop(0,'#f2e9b8'); g.addColorStop(.45,'#5fb8b2'); g.addColorStop(1,'#0c4a5e');
  x.fillStyle=g; x.fillRect(0,0,4,256);
  const s=atob(c.toDataURL('image/png').split(',')[1]);
  return pngDegradado=Uint8Array.from(s,t=>t.charCodeAt(0));
}

function glb(piezas, escala) {
  const trozos=[], vistas=[], acc=[], mallas=[], mats=[]; let pos=0;
  const agrega=(u8,target)=>{ const pad=(4-pos%4)%4; if(pad){trozos.push(new Uint8Array(pad));pos+=pad;} vistas.push({buffer:0,byteOffset:pos,byteLength:u8.length,...(target?{target}:{})}); trozos.push(u8); pos+=u8.length; return vistas.length-1; };
  const acceso=(arr,tipo,comp,target,extra={})=>{ acc.push({bufferView:agrega(new Uint8Array(arr.buffer),target),componentType:comp,count:arr.length/{SCALAR:1,VEC2:2,VEC3:3}[tipo],type:tipo,...extra}); return acc.length-1; };
  const img=agrega(degradado());
  const prims=[];
  for (const g of piezas) {
    if (!g.idx.length) continue;
    const gl=p=>[p[0],p[2],-p[1]], P=new Float32Array(g.pos.flatMap(p=>gl(p).map(t=>t*escala))), N=new Float32Array(g.nor.flatMap(p=>gl(p)));
    const mn=[1/0,1/0,1/0], mx=[-1/0,-1/0,-1/0];
    for (let i=0;i<P.length;i++) { mn[i%3]=Math.min(mn[i%3],P[i]); mx[i%3]=Math.max(mx[i%3],P[i]); }
    const at={POSITION:acceso(P,'VEC3',5126,34962,{min:mn,max:mx}),NORMAL:acceso(N,'VEC3',5126,34962)};
    if (g.textura) at.TEXCOORD_0=acceso(new Float32Array(g.uv.flat()),'VEC2',5126,34962);
    mats.push({doubleSided:!g.textura,...(g.alfa?{alphaMode:'BLEND'}:{}),pbrMetallicRoughness:{metallicFactor:0,roughnessFactor:.65,baseColorFactor:[...g.color,g.alfa||1],...(g.textura?{baseColorTexture:{index:0}}:{})}});
    prims.push({attributes:at,indices:acceso(new Uint32Array(g.idx),'SCALAR',5125,34963),material:mats.length-1});
  }
  mallas.push({primitives:prims});
  const bin=(pos+3)&~3;
  const json={asset:{version:'2.0'},scene:0,scenes:[{nodes:[0]}],nodes:[{mesh:0}],meshes:mallas,materials:mats,accessors:acc,bufferViews:vistas,buffers:[{byteLength:bin}],
    images:[{bufferView:img,mimeType:'image/png'}],samplers:[{wrapS:33071,wrapT:33071}],textures:[{source:0,sampler:0}]};
  let j=new TextEncoder().encode(JSON.stringify(json)); const jl=(j.length+3)&~3;
  const out=new Uint8Array(12+8+jl+8+bin), dv=new DataView(out.buffer); out.fill(32,20,20+jl);
  dv.setUint32(0,0x46546C67,true); dv.setUint32(4,2,true); dv.setUint32(8,out.length,true);
  dv.setUint32(12,jl,true); dv.setUint32(16,0x4E4F534A,true); out.set(j,20);
  dv.setUint32(20+jl,bin,true); dv.setUint32(24+jl,0x004E4942,true);
  let o=28+jl; for (const t of trozos) { out.set(t,o); o+=t.length; }
  return new Blob([out],{type:'model/gltf-binary'});
}

const lin=h=>[1,3,5].map(i=>{const c=parseInt(h.slice(i,i+2),16)/255;return c<=.04045?c/12.92:((c+.055)/1.055)**2.4;});
const E3=[[1,0,0],[0,1,0],[0,0,1]];

/* Superficie m coloreada por altura; m0 es la superficie completa (da el rango de alturas) */
function piezaSuperficie(m, m0, color) {
  const g=pieza(color,true), zs=m0.P.map(p=>p[2]), z0=Math.min(...zs), z1=Math.max(...zs), n=m.P.length;
  for (const sg of [1,-1]) m.P.forEach((p,i)=>{ g.pos.push(p); g.nor.push(m.N[i].map(t=>sg*t)); g.uv.push([.5,1-(p[2]-z0)/(z1-z0)]); });
  for (const t of m.T) g.idx.push(t[0],t[1],t[2], n+t[0],n+t[2],n+t[1]);
  return g;
}

/* Ejes X, Y, Z con flecha y letra; vista: plano que se mira de frente, o -1 */
function piezasEjes(ejes, escala, r, vista) {
  return ['#c0392b','#2e8b57','#2c5fb3'].map((col,e)=>{
    const g=pieza(lin(col)), [a,b]=ejes[e], d=E3[e], al=.018/escala;
    tubo(g,[d.map(t=>t*a),d.map(t=>t*(b-al*.8))],false,r*.75,E3[(e+1)%3]);
    cono(g,d.map(t=>t*b),d,al,.006/escala);
    letra(g,e,d.map(t=>t*(b+.016/escala)),.013/escala,r*.6,vista);
    return g;
  });
}

/* Contorno del plano coordenada[eje] = k */
function piezaMarco(ejes, eje, k, r) {
  const g=pieza(lin('#f2a65a')), [e,f]=[0,1,2].filter(t=>t!==eje), [A,B]=ejes[e].map(t=>t*.94), [C,D]=ejes[f].map(t=>t*.94);
  const P=(x,y)=>{const p=[0,0,0];p[eje]=k;p[e]=x;p[f]=y;return p;};
  tubo(g,[P(A,C),P(B,C),P(B,D),P(A,D)],true,r,E3[eje]);
  return g;
}

function bola(g, c, r) {
  const A=10, B=16, base=g.pos.length;
  for (let i=0;i<=A;i++) for (let j=0;j<=B;j++) {
    const u=Math.PI*i/A, w=TAU*j/B, n=[Math.sin(u)*Math.cos(w),Math.sin(u)*Math.sin(w),Math.cos(u)];
    g.nor.push(n); g.pos.push(n.map((t,d)=>c[d]+r*t));
  }
  for (let i=0;i<A;i++) for (let j=0;j<B;j++) { const a=base+i*(B+1)+j, b=a+B+1; g.idx.push(a,b,b+1, a,b+1,a+1); }
}

/* ---------- Visor: carga cada modelo nuevo sin perder la posición de la cámara ---------- */
function visor(mv, construye, alCargar) {
  let url=null, ocupado=false, pendiente=false, orbita=null;
  mv.addEventListener('camera-change',e=>{ if(e.detail.source==='user-interaction') orbita=mv.getCameraOrbit().toString(); });
  function dibuja() {
    if (ocupado) { pendiente=true; return; }
    ocupado=true;
    const vieja=url;
    url=URL.createObjectURL(construye());
    const fin=()=>{ mv.removeEventListener('load',fin); mv.removeEventListener('error',fin); if(vieja) URL.revokeObjectURL(vieja); ocupado=false; alCargar(); if(pendiente){pendiente=false;dibuja();} };
    mv.addEventListener('load',fin); mv.addEventListener('error',fin);
    if (orbita) mv.cameraOrbit=orbita;
    mv.src=url;
  }
  return {dibuja, mira:o=>{ orbita=mv.cameraOrbit=o; }};
}
const VISTAS={'-1':'128deg 68deg auto',0:'90deg 90deg auto',1:'0deg 90deg auto',2:'0deg 0deg auto'};
const avisoRA=mv=>mv.canActivateAR?'':'Para ver la superficie sobre tu mesa, abre esta página en un celular: Chrome en Android o Safari en iPhone.';

/* Igualdad, o aproximación si el valor mostrado está redondeado */
const signo=t=>Math.abs(t-Math.round(t*100)/100)<1e-9?'=':'≈';
const ig=t=>`${signo(t)} ${num(t)}`;
