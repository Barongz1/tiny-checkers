import json,os,sys,urllib.request as u
U=os.environ["MAKEFUN_ENV_URL"]
F="abcdefgh";M=100000;BUD=9000;KV=130
N=[];T=[-1]*128;J=[-1]*128
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1);N.append(F[f]+str(r+1))
 for d in range(4):
  a=1-d//2*2;b=d%2*2-1;x,y=r+a,f+b
  if 0<=x<8 and 0<=y<8:T[q*4+d]=x*4+(y>>1)
  x,y=r+2*a,f+2*b
  if 0<=x<8 and 0<=y<8:J[q*4+d]=x*4+(y>>1)
D=((0,1),(2,3),(0,1,2,3))
P=[-1,8,4,8,0,0,0,-1,1,5,5,2,4,7,7,3,6,10,10,7,11,14,14,10,15,16,16,16,0,0,0,-1]
Q=[-6,0,3,-3,0,6,3,-3,0,6,9,3,6,12,9,3,3,9,12,6,3,9,6,0,-3,3,6,0,-3,3,0,-6]
Pr=P[::-1];Qr=Q[::-1]
def p(t):
 a=t.split();s=a[0]
 B=sum(1<<i for i,c in enumerate(s)if c in"bB")
 W=sum(1<<i for i,c in enumerate(s)if c in"wW")
 K=sum(1<<i for i,c in enumerate(s)if c in"BW")
 return B,W,K,0 if a[1]=="b" else 1,int(a[2])
def j(us,th,s,q,k,f,c,o,pt=None,pa=""):
 n=0
 for d in D[2 if k else s]:
  m=T[q*4+d];l=J[q*4+d]
  if l<0:continue
  if th>>m&1 and not(us|th)>>l&1:
   n=1;w=not k and l>>2==7-s*7;v=f|l<<5|(c|(1<<m))<<10
   if w:
    o.append(v|1<<42)
    if pt is not None:pt[v|1<<42]=pa+N[l]
   else:j(us,th^(1<<m),s,l,k,f,c|(1<<m),o,pt,pa+N[l])
 if not n and c:
  v=f|q<<5|c<<10;o.append(v)
  if pt is not None:pt[v]=pa
def G(B,W,K,s,pt=None):
 us=B if s==0 else W;th=W if s==0 else B;o=[];z=B|W;m=us
 while m:
  b=m&-m;q=b.bit_length()-1;m^=b;j(us^b,th,s,q,K>>q&1,q,0,o,pt,N[q])
 if o:return o
 m=us
 while m:
  b=m&-m;q=b.bit_length()-1;m^=b;k=K>>q&1
  for d in D[2 if k else s]:
   t=T[q*4+d]
   if t>=0 and not z>>t&1:
    w=not k and t>>2==7-s*7;o.append(q|t<<5|(1<<42 if w else 0))
 return o
def V(B,W,K,s,mv):
 f=mv&31;t=(mv>>5)&31;c=mv>>10&0xFFFFFFFF
 if s==0:b=B^(1<<f)|(1<<t);w=W&~c
 else:w=W^(1<<f)|(1<<t);b=B&~c
 k=K&~c
 if K>>f&1:k=k^(1<<f)|(1<<t)
 elif mv>>42&1:k|=1<<t
 return b,w,k
def E(B,W,K,s):
 a=v=0
 for m,sg,X,Y in((B,1,P,Q),(W,-1,Pr,Qr)):
  while m:
   b=m&-m;q=b.bit_length()-1;m^=b
   if K>>q&1:a+=sg*KV;v+=sg*Y[q]
   else:a+=sg*100;v+=sg*X[q]
 t=a+v+a*(24-B.bit_count()-W.bit_count())//96
 return t if s==0 else -t
class A(Exception):pass
Nn=[0];TT={}
def S(B,W,K,s,q,p,d,a,b,g):
 Nn[0]+=1
 if Nn[0]>BUD:raise A
 if q>=40:return 0
 v=G(B,W,K,s)
 if not v:return -M+p
 if g>=400:return 0
 if d<=0 and not(v[0]>>10)&0xFFFFFFFF:return E(B,W,K,s)
 y=B|W<<32|K<<64|s<<96|q<<97;z=TT.get(y);t=-1
 if z:
  t=z[3]
  if z[0]>=d:
   r=z[1]
   if z[2]==1:return r
   if z[2]==2 and r>=b:return r
   if z[2]==3 and r<=a:return r
 if len(v)>1:
  kl=KL[p]
  def k(mv):
   if mv==t:return 1<<30
   c=mv>>10&0xFFFFFFFF
   if c:return(1<<28)+c.bit_count()*16+mv>>42&1
   if mv>>42&1:return 1<<27
   f=mv&1023
   if f==kl[0]:return(1<<26)+2
   if f==kl[1]:return(1<<26)+1
   return HI[f]
  v.sort(key=k,reverse=True)
 a0=a;be=-M-1;bm=v[0]
 for mv in v:
  nb,nw,nk=V(B,W,K,s,mv)
  r=-S(nb,nw,nk,1-s,0 if mv>>10&0xFFFFFFFF else q+1,p+1,d-1,-b,-a,g+1)
  if r>be:be=r;bm=mv
  if r>a:a=r
  if a>=b:
   if not mv>>10&0xFFFFFFFF and not mv>>42&1:
    kl=KL[p];f=mv&1023
    if kl[0]!=f:kl[1]=kl[0];kl[0]=f
    HI[f]+=d*d+1
   break
 if abs(be)<M-1000:TT[y]=(d,be,3 if be<=a0 else(2 if be>=b else 1),bm)
 if len(TT)>3e5:TT.clear()
 return be
def R(B,W,K,s,q,g):
 global KL,HI
 pt={};v=G(B,W,K,s,pt)
 if not v:return None
 t=lambda mv:pt.get(mv,N[mv&31]+N[mv>>5&31])
 if len(v)==1:return t(v[0])
 KL=[[-1]*2 for _ in range(64)];HI=[0]*1024
 o=list(v);be=v[0]
 for d in range(1,13):
  Nn[0]=0
  try:
   a=-M-1;c=[]
   for mv in o:
    nb,nw,nk=V(B,W,K,s,mv)
    r=-S(nb,nw,nk,1-s,0 if mv>>10&0xFFFFFFFF else q+1,1,d-1,-M-1,-a,g+1)
    c.append((r,mv))
    if r>a:a=r
   c.sort(key=lambda x:-x[0]);be=c[0][1];o=[mv for _,mv in c]
   if c[0][0]>=M-200:break
  except A:break
 return t(be)
def P2(h,b):
 r=u.Request(U+h,data=json.dumps(b).encode(),headers={"content-type":"application/json"})
 try:
  with u.urlopen(r) as x:return json.load(x)
 except Exception:sys.exit(h)
while True:
 g=P2("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  B,W,K,s,q=p(g["position"]);mv=R(B,W,K,s,q,g["plies"])
  if mv is None:g=P2("/resign",{"game":g["game"]});break
  g=P2("/move",{"game":g["game"],"move":mv})
