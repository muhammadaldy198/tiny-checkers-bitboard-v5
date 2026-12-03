import json,os,sys,urllib.request as R;U=os.getenv("MAKEFUN_ENV_URL")or sys.exit(1);RK=[i//4 for i in range(32)];F=[2*(i%4)+(RK[i]&1)for i in range(32)];SH=((235802126,3,15790320,4),(252645135,4,7368816,5),(235802112,-5,4042322160,-4),(252645120,-4,1886417008,-3))
A=(0,1,3,6,11,18,28,0);C=(0,1,3,4,4,3,1,0);mb=[100+A[r]+C[f]for r,f in zip(RK,F)];mw=[100+A[7-r]+C[f]for r,f in zip(RK,F)];V=((mb,[130]*32),([-x for x in mw],[-130]*32));MV=(100,130);MT=10**5;TT={};ND=0;BM=0;NM=[chr(97+f)+str(r+1)for r,f in zip(RK,F)]
SHF=[lambda b,a=a,e=e,c=c,o=o:(b&a)<<e|(b&c)<<o if e>0 else(b&a)>>-e|(b&c)>>-o for a,e,c,o in SH]
def src(t,d):e,o=SH[d][1],SH[d][3];return t-(e if RK[t]&1 else o)
def bits(b):
 while b:l=b&-b;yield l.bit_length()-1;b^=l
def gen(B,W,K,sd):
 own=B if sd==0 else W;opp=W if sd==0 else B;occ=B|W;em=~occ;kg=own&K;dp=(own,own,kg,kg)if sd==0 else(kg,kg,own,own);cs=0
 for d in range(4):
  if dp[d]:
   mid=SHF[d](dp[d])&opp
   if mid:
    for t in bits(SHF[d](mid)&em):cs|=1<<src(src(t,d),d)
 mv=[];far=7*(1-sd)
 if cs:
  for i in bits(cs):
   ik=K>>i&1;ds=range(4)if ik else range(sd*2,sd*2+2);ot=own^(1<<i);st=[(opp,i,0)]
   while st:
    op,pos,cap=st.pop();oc=ot|op|1<<pos;anyc=0
    for d in ds:
     mid=SHF[d](1<<pos)&op;land=SHF[d](mid)&~oc if mid else 0
     if not land:continue
     anyc=1;j=mid.bit_length()-1;t=land.bit_length()-1;c2=cap|1<<j
     if not ik and RK[t]==far:mv.append(i|t<<5|1<<10|c2<<11)
     else:st.append((op^(1<<j),t,c2))
    if not anyc and cap:mv.append(i|pos<<5|cap<<11)
  return mv,1
 for d in range(4):
  if dp[d]:
   for t in bits(SHF[d](dp[d])&em):
    i=src(t,d);mv.append(i|t<<5|((K>>i&1)==0 and RK[t]==far)<<10)
 return mv,0
def mk(st,m,cap):
 B,W,K,sd,sc,mt,nc=st;fr=m&31;to=m>>5&31;pr=m>>10&1;cp=m>>11;ik=K>>fr&1;v=V[sd];sc+=v[ik or pr][to]-v[ik][fr];mt+=(1-2*sd)*(MV[ik or pr]-MV[ik])
 for j in bits(cp):
  ck=K>>j&1;sc-=V[1-sd][ck][j];mt+=(1-2*sd)*MV[ck]
 K&=~cp
 if sd==0:B^=(1<<fr)^(1<<to);W&=~cp
 else:W^=(1<<fr)^(1<<to);B&=~cp
 if ik:K^=(1<<fr)^(1<<to)
 elif pr:K|=1<<to
 return B,W,K,1-sd,sc,mt,(nc+1)*(1-cap)
class X(Exception):pass
def sr(st,dp,al,be,ply):
 global ND,BM;ND+=1
 if ND>2e4:raise X
 B,W,K,sd,sc,mt,nc=st
 if nc>=40:return 0
 mv,cap=gen(B,W,K,sd)
 if not mv:return-MT+ply
 if dp<=0:
  if not cap:
   em=~(B|W);bm=((SHF[0](B)|SHF[1](B)|SHF[2](B&K)|SHF[3](B&K))&em).bit_count();wm=((SHF[0](W&K)|SHF[1](W&K)|SHF[2](W)|SHF[3](W))&em).bit_count();e=sc+mt*(24-(B|W).bit_count())//64+3*(bm-wm);return e if sd==0 else-e
  best=-MT-1
  for m in mv:
   v=-sr(mk(st,m,1),dp-1,-be,-al,ply+1)
   if v>best:
    best=v
    if v>al:
     al=v
     if al>=be:break
  return best
 key=B|W<<32|K<<64|sd<<96;en=TT.get(key);tm=en[3]if en else 0
 if en and en[0]>=dp and ply and(not en[1] or(en[2]>=be if en[1]==1 else en[2]<=al)):return en[2]
 mv.sort(key=lambda m:(m==tm,(m>>11).bit_count(),m>>10&1),reverse=True)
 a0=al;best=-MT-1;bm=mv[0]
 for ix,m in enumerate(mv):
  ex=m>>10&1
  if ix==0:v=-sr(mk(st,m,cap),dp-1+ex,-be,-al,ply+1)
  else:
   rd=dp>=3 and ix>=3 and not cap and not ex;v=-sr(mk(st,m,cap),dp-1-rd+ex,-al-1,-al,ply+1)
   if v>al and(rd or v<be):v=-sr(mk(st,m,cap),dp-1+ex,-be,-al,ply+1)
  if v>best:
   best=v;bm=m
   if v>al:
    al=v
    if al>=be:break
 if ply==0:BM=bm
 if not en or dp>=en[0]:TT[key]=(dp,2*(best<=a0)+(best>=be),best,bm)
 return best
def choose(st):
 global ND;mv,_=gen(st[0],st[1],st[2],st[3])
 if len(mv)==1:return mv[0]
 ND=0
 for dp in range(1,64):
  try:sr(st,dp,-MT-1,MT+1,0)
  except X:break
  if ND>8e3:break
 return BM
post=lambda p,b:json.load(R.urlopen(R.Request(U+p,data=json.dumps(b).encode())))
while 1:
 g=post("/game",{});TT.clear()
 if g["status"]=="done":break
 while g["status"]=="your_move":
  p=g["position"].split();sd=p[1]=="w";B=W=K=sc=mt=0
  for i,ch in enumerate(p[0]):
   if ch==".":continue
   s=ch in"wW";ik=ch.isupper();W|=s<<i;B|=(1-s)<<i;K|=ik<<i;sc+=V[s][ik][i];mt+=(1-2*s)*MV[ik]
  m=choose((B,W,K,sd,sc,mt,int(p[2])));ch=next((x for x in g["legal_moves"]if x[:2]==NM[m&31]and x[-2:]==NM[m>>5&31]),g["legal_moves"][0]);g=post("/move",{"game":g["game"],"move":ch})
