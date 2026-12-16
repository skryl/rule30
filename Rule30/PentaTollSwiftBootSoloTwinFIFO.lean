import Rule30.PentaTollSwiftBootSoloTwin

/-! One local station returns two unary fields in order. A complete
block of pickups must be exactly the seed and all the pulse words
from earlier blocks. This generation-wise FIFO law is equivalent
to the two simultaneous counter updates. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Twin
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def date (a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => date a b k+size a b k

def Block (x : Row) (a b k : Nat) :=
  segment (seen x) (date a b k) (size a b k)=step a b k
def Copy (x : Row) (a b k : Nat) :=
  segment (seen x) 0 (date a b (k+1))=pair a b++sent x (date a b k)
def Ordered (x : Row) (a b n : Nat) := ∀k,k<n → Copy x a b k
def Complete (x : Row) (a b n : Nat) := ∀k,k<n → Block x a b k

variable {x : Row} {a b k n : Nat}

theorem base (x : Row) (a b : Nat) : Copy x a b 0 ↔ Block x a b 0 := by
  simp [Copy,Block,date,sent,step]

theorem Block.next (h : Live x) (g : Block x a b k) :
    sent x (date a b (k+1))=sent x (date a b k)++step a b (k+1) := by
  rw [date,output h,g,update]

theorem following (h : Live x) (r : Copy x a b k) (g : Block x a b k) :
    Copy x a b (k+1) ↔ Block x a b (k+1) := by
  unfold Copy
  rw [show date a b (k+1+1)=date a b (k+1)+size a b (k+1) from rfl,
    FIFO.merge,Nat.zero_add,r,g.next h,←List.append_assoc (pair a b) (sent x (date a b k))]
  exact ⟨List.append_cancel_left,congrArg (fun y=>(pair a b++sent x (date a b k))++y)⟩

theorem equivalent (h : Live x) (a b n : Nat) :
    Ordered x a b n ↔ Complete x a b n := by
  constructor
  · intro u j l
    induction j with
    | zero => exact (base x a b).mp (u 0 l)
    | succ j ih => exact (following h (u j (by omega)) (ih (by omega))).mp (u _ l)
  intro u j l
  induction j with
  | zero => exact (base x a b).mpr (u 0 l)
  | succ j ih => exact (following h (ih (by omega)) (u j (by omega))).mpr (u _ l)

theorem Ordered.balance (h : Live x) (v : Ordered x a b n) (l : k≤n) :
    segment (seen x) 0 (date a b k)++step a b k=pair a b++sent x (date a b k) := by
  cases k with
  | zero => simp [date,step,segment,sent]
  | succ k =>
    have t := (equivalent h a b n).mp v k (by omega)
    rw [v k l,t.next h,List.append_assoc]

theorem paired (m n : Nat) : date m (m+1) n=Grow.cut m (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [date,ih,show 2*(n+1)=2*n+1+1 by omega,Grow.cut,Grow.cut,size];omega

theorem two (h : Live x) (t : Grow.Live x) (m n : Nat)
    (u : Grow.Ordered x m (2*n)) : Ordered x m (m+1) n := by
  have e := (Grow.generations t m (2*n)).1.mp u
  apply (equivalent h _ _ _).mpr
  intro k l
  have b := e (2*k+1) (by omega)
  rw [Grow.Round,Grow.cut] at b
  rw [Block,paired,show size m (m+1) k=(m+2*k+1)+(m+(2*k+1)+1) by unfold size;omega,
    FIFO.merge,e (2*k) (by omega),b,step,pair,show m+1+2*k=m+(2*k+1) by omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Twin
