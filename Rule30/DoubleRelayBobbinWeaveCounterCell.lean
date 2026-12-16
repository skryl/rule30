import Rule30.DoubleRelayBobbinWeaveCounterDefs
import Rule30.DoubleRelayBobbinWeaveArrayDefs

/-! Geometry and local instructions. An array at level k has
2^(k+1) cells. Only its mathematical description mentions k. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {Q : Type}

def width (k : Nat) := 2^(k+1)
def Fits (s : Two.Config Q) (k : Nat) := s.x<width k ∧ s.y<width k
def Room (s : Two.Config Q) (k : Nat) := s.x+1<width k ∧ s.y+1<width k

def address (k x : Nat) := Index.reverse (k+1) x
def label (k x i : Nat) := decide (i=address k x)

def fresh (q : Q) (x y fst mid : Bool) : Cell Q :=
  ⟨q,.start,x,y,fst,mid,true,false,Index.init⟩

def origin (s : Two.Config Q) (k i : Nat) :=
  fresh s.pc (label k s.x i) (label k s.y i) (decide (i=0)) (decide (i=2^k))
def checked (s : Two.Config Q) (k i : Nat) : Cell Q :=
  {origin s k i with phase := .check}

def summary (o : Order Q) (s : Two.Config Q) (k d i : Nat) :=
  let j := address k (chosen o s)
  if o.down then Index.run i j d else Index.run j i d
def pending (o : Order Q) (s : Two.Config Q) (k d i : Nat) : Cell Q :=
  {origin s k i with phase := .split, active := Index.active d i, test := summary o s k d i}
def digit (o : Order Q) (s : Two.Config Q) (k d i : Nat) : Cell Q :=
  {pending o s k d i with phase := .feed,active := Index.active (d+1) i,digit := i.testBit d}
def compared (o : Order Q) (s : Two.Config Q) (k d i : Nat) : Cell Q :=
  {digit o s k d i with phase := .finish,test := summary o s k (d+1) i}

def pack (k : Nat) (f : Nat → Cell Q) := Index.array (width k) f
def encode (s : Two.Config Q) (k : Nat) := pack k (origin s k)

def pick (o : Order Q) (c : Cell Q) := if o.useX then c.x else c.y

def double (c : Cell Q) : List (Cell Q) :=
  [{c with phase := .check},
    {fresh c.pc false false false false with phase := .check}]

def check (o : Order Q) (z : Bool) (c : Cell Q) :=
  if o.down && z then {c with phase := .start,pc := o.zero}
  else {c with phase := .split}

def scatter (b : Bool) (c : Cell Q) :=
  {c with phase := .feed,active := c.active && b,digit := !b}

def feed (o : Order Q) (b : Bool) (c : Cell Q) :=
  {c with phase := .finish, test := if o.down then Index.feed c.test c.digit b
    else Index.feed c.test b c.digit}

def finish (o : Order Q) (b : Bool) (c : Cell Q) :=
  if b then
    if o.useX then fresh o.next (Index.accept c.test) c.y c.first c.middle
    else fresh o.next c.x (Index.accept c.test) c.first c.middle
  else {c with phase := .split,digit := false}

theorem width_double (k : Nat) : width (k+1)=2*width k := by
  rw [width,width,Nat.pow_succ,Nat.mul_comm]

theorem positive (k : Nat) : 0<width k := Nat.two_pow_pos _

theorem room (s : Two.Config Q) (k : Nat) (e : Fits s k) : Room s (k+1) := by
  have := positive k
  rw [Room,width_double];unfold Fits at e;omega

theorem Room.fits {s : Two.Config Q} {k : Nat} (e : Room s k) : Fits s k := by
  unfold Room at e;unfold Fits;omega

theorem nextFits (p : Program Q) (s : Two.Config Q) (k : Nat) (e : Fits s k) :
    Fits (Two.step p s) (k+1) := by
  have v := room _ _ e
  unfold Room at v
  cases h : p s.pc <;> simp only [Two.step,h,Fits] <;> (try split) <;> (try simp only) <;> omega

theorem chosenRoom (o : Order Q) (s : Two.Config Q) (k : Nat) (e : Room s k) :
    chosen o s+1<width k := by
  rw [chosen];split
  · exact e.1
  exact e.2

theorem growing (s : Two.Config Q) (k i : Nat) (e : Fits s k) :
    double (origin s k i)=[checked s (k+1) (2*i),checked s (k+1) (2*i+1)] := by
  have x : address (k+1) s.x=2*address k s.x := Index.double _ _ e.1
  have y : address (k+1) s.y=2*address k s.y := Index.double _ _ e.2
  have m : 2^(k+1)=2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
  have even (a b : Nat) : decide (2*a=2*b)=decide (a=b) := by
    simp;omega
  have odd (a b : Nat) : decide (2*a+1=2*b)=false := decide_eq_false (by omega)
  simp only [double,origin,checked,label,x,y,m,even,odd,
    show decide (2*i=0)=decide (i=0) by simp;omega,show decide (2*i+1=0)=false from
      decide_eq_false (by omega)]
  rfl

end Rule30.DoubleRelay.Bobbin.Weave.Counter
