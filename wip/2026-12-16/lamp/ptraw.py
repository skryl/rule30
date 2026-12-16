from phcheck import test
O=(503273,375229,328065)
U=(389819,484867,447952)
V=(312126,98978,182520)
W=(459320,409004,110447)
E=(391525,323819,289602)
L=(382372,379288,518982)
X=(391056,370499,124142)
Y=(95822,43347,164335)
rec=[(O,1258,1250,1249,801),(U,1249,801,801,3809),(V,801,3809,3815,2855),(W,3815,2855,2852,420),
     (E,2852,420,422,1254),(L,422,1254,1249,801),(X,2852,420,1258,1250),(Y,2852,420,1250,1258)]
P=(78,238,26,50,178)
def phase(v):return P.index(v>>4)
def pin(v):return v>>3&1
def lamp(v):return int(phase(v)==4 and not pin(v))
def line(t):
 q,a,b,y,z=t
 return " ".join(map(str,[3,phase(a),phase(b),0,a,b,*q,y,z]))
if __name__=='__main__':
 for t in rec:
  for b in [0,1]:
   s=line(t)
   if t[0]==Y:s=s.replace("3 4 2","3 2 4")
   print(t,b,test(s,b,False)[:3])
   if t[0]==E:print("flipped",test(line(t),b,True))
