import Rule30.CompassTallyClock

/-!
The quantity A is a unary distance on one side of the parity cell
of B. A changes every tick until zero. A zero command lasts longer
and includes the complete scan of B. The row at the next command
is exactly its own encoding, in the frame moving right each tick.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open HeadContact (Train)
open Ruler (frame add)

structure Board where
  e : Train
  i : Nat
  room : 5≤e.distance i

def nextB (a b : Nat) := if a=0 then b+1 else b
def flag (a : Nat) := decide (a=0)
def parity (b : Nat) := decide (b%2=0)

theorem bump (a b : Nat) : nextB a b=b+(flag a).toNat ∧
    parity (nextB a b)=(parity b ^^ flag a) := by
  by_cases h : a=0
  · by_cases p : b%2=0
    · simp [nextB,parity,flag,h,p,show (b+1)%2≠0 by omega]
    simp [nextB,parity,flag,h,p,show (b+1)%2=0 by omega]
  simp [nextB,flag,h]

namespace Board
variable (q : Board)

def cap := (q.e.distance q.i-3)/2
def L := q.cap+1
def w := q.e.site-2*↑q.L
def r := q.e.ray q.i
def tap (j : Nat) := q.e.ray (q.i+j)
def pulse (a : Nat) := q.w+2*↑a
def age (a : Nat) := q.L-a
def P := q.e.spacing q.i
def span (b : Nat) := q.P*stride b
def nextA (a : Nat) := if a=0 then q.cap else a-1
def cost (a b : Nat) := if a=0 then q.span b-q.cap else 1

def epoch (b : Nat) := q.e.phase (2^q.i*rank b)
def row (a b : Nat) := frame (q.epoch b) (q.age a)

theorem limit : 0<q.cap ∧ q.L<q.P := by
  have h := q.room
  have hi := (q.e.bounds q.i).2
  unfold L cap P
  omega

theorem positions : q.w=q.r+1 ∨ q.w=q.r+2 := by
  have h := q.room
  unfold w r L cap Train.ray
  omega

theorem order {a : Nat} (h : a≤q.cap) :
    0<q.age a ∧ q.age a≤q.L ∧ q.pulse a+2*↑(q.age a)=q.e.site ∧
    q.r<q.w ∧ q.w≤q.pulse a ∧ q.pulse a+1<q.e.site := by
  have u := q.positions
  unfold pulse age w L at *
  omega

theorem decreasing {j k : Nat} (h : j<k) : q.tap k<q.tap j := by
  have a := q.e.increasing (show q.i+j<q.i+k by omega)
  unfold tap Train.ray
  omega

theorem first : q.tap 0=q.r := rfl

theorem below (j : Nat) : q.tap j≤q.r := by
  by_cases e : j=0
  · rw [e,q.first];exact Int.le_refl _
  have g := q.decreasing (show 0<j by omega)
  rw [q.first] at g
  omega

theorem positive (a b : Nat) : 0<q.cost a b := by
  have h := q.limit.2
  have v : q.P≤q.span b := Nat.le_mul_of_pos_right _ (by unfold stride;omega)
  unfold L at h
  unfold cost
  split <;> omega

theorem bound {a : Nat} (h : a≤q.cap) : q.nextA a≤q.cap := by
  unfold nextA
  split <;> omega

theorem advance (b : Nat) : frame (q.epoch b) (q.span b)=q.epoch (b+1) := by
  rw [epoch,epoch,jump,Nat.mul_add,Train.phase_add,span,P,Train.spacing,Nat.mul_assoc]

theorem count {a : Nat} (h : a≤q.cap) (b : Nat) {u : Nat} (hu : u≤a) :
    frame (q.row a b) u=q.row (a-u) b := by
  rw [row,row,←add,show q.age a+u=q.age (a-u) by unfold age L;omega]

theorem reset (b : Nat) :
    frame (q.row 0 b) (q.cost 0 b)=q.row q.cap (b+1) := by
  have h := q.positive 0 b
  rw [row,row,←q.advance,←add,←add]
  simp only [age,L,cost,if_true] at *
  rw [show q.cap+1-0+(q.span b-q.cap)=q.span b+(q.cap+1-q.cap) by omega]

theorem step {a : Nat} (h : a≤q.cap) (b : Nat) :
    frame (q.row a b) (q.cost a b)=q.row (q.nextA a) (nextB a b) := by
  by_cases z : a=0
  · rw [z,nextA,nextB,if_pos rfl,if_pos rfl]
    exact q.reset b
  rw [cost,nextA,nextB,if_neg z,if_neg z,if_neg z]
  exact q.count h b (by omega)

def next (s : Nat × Nat) := (q.nextA s.1, nextB s.1 s.2)

def elapsed (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => q.cost a b+elapsed (q.nextA a) (nextB a b) n

theorem simulation {a : Nat} (h : a≤q.cap) (b n : Nat) :
    let s := iterateSource q.next (a,b) n
    n≤q.elapsed a b n ∧ s.1≤q.cap ∧
      frame (q.row a b) (q.elapsed a b n)=q.row s.1 s.2 := by
  induction n generalizing a b with
  | zero => exact ⟨Nat.zero_le _,h,Ruler.origin _⟩
  | succ n ih =>
    rw [iterateSource,elapsed,add,q.step h]
    obtain ⟨u,v,f⟩ := ih (q.bound h) (nextB a b)
    have := q.positive a b
    exact ⟨by omega,v,f⟩

/-- Every value of the growing count has a full countdown to zero.
This includes the first, possibly partial countdown. -/
theorem visit {a : Nat} (h : a≤q.cap) (b n : Nat) :
    ∃ t, n≤t ∧ frame (q.row a b) t=q.row 0 (b+n) := by
  induction n with
  | zero =>
    refine ⟨a,Nat.zero_le _,?_⟩
    simpa using q.count h b (Nat.le_refl _)
  | succ n ih =>
    obtain ⟨t,u,f⟩ := ih
    have p := q.positive 0 (b+n)
    refine ⟨t+q.cost 0 (b+n)+q.cap,by omega,?_⟩
    rw [add _ _ q.cap,add,f,q.reset,q.count (Nat.le_refl q.cap) _ (Nat.le_refl _),
      Nat.sub_self,Nat.add_assoc]

end Board
end Rule30.Rotor.Front.Pair.Compass.Tally
