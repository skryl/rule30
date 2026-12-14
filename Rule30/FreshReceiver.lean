import Rule30.Fresh
import Rule30.RetainBranch

/-!
The very sites first written by the growing disturbance are used as
registers by the retained selector. As a diagnostic, suppress just
one newly-written bit at the instant of its first appearance. Its
effect is detectable at *every* future dispatch, with the same clock.
-/
namespace Rule30.Rotor.Fresh
open Ruler Retain

variable {x y z : Row} {j : Int} {t p m base : Nat} {s : Slot}

/-- One-bit diagnostic. No change is made during either continuation. -/
def restoreOne (x : Row) (j : Int) (t : Nat) : Row :=
  fun i => if i=j then frame ground t j else frame x t i

def alternate (x : Row) (j : Int) (t n : Nat) := frame (restoreOne x j t) (n-t)

theorem First.persistent (h : First x j t) {n : Nat} (e : t≤n) :
    Rightmost (alternate x j t n) (frame x n) j := by
  have q : Rightmost (restoreOne x j t) (frame x t) j :=
    ⟨by rw [restoreOne,if_pos rfl];exact Ne.symm h.changed,fun i hi => if_neg (by omega)⟩
  have r := front q (n-t)
  rw [← add _ t,show t+(n-t)=n by omega] at r
  exact r

def output (q : Row) (j : Int) := q (j-3) ^^ frame q 80 (j-3)
def dispatch (q : Row) (j : Int) := frame q 6435 (j-1)
def writeLow (q : Row) (j : Int) := frame q 6515 (j-2)≠frame q 6435 (j-2)
def writeHigh (q : Row) (j : Int) := frame q 6515 (j-3)≠frame q 6435 (j-3)

structure Use (q : Row) (j : Int) : Prop where
  read : output q j=(if q j then q (j-2) else q (j-1))
  address : dispatch q j=(q (j-1) ^^ !q j)
  low : writeLow q j ↔ dispatch q j=false
  high : writeHigh q j ↔ dispatch q j=true

theorem use (h : Station x j p s) (port : Port x j s)
    (e : Above y (frame x s.get) j) : Use y j := by
  have read := (h.take e).1.2
  obtain ⟨z,b,c⟩ := port
  rw [← c] at e
  obtain ⟨power,f,g⟩ := b.follow (by decide) e
  have lo := congrArg Bank.low power.instruction
  have hi := congrArg Bank.high power.instruction
  simp only [observe,Bank.instruction,← add,show 6435+80=6515 by rfl] at lo hi
  refine ⟨?_,f.trans g,?_,?_⟩
  · rw [output,read];simp [reg,Triple.selected,Bool.xor_assoc]
  · rw [writeLow,lo,dispatch]
    exact (show ∀ a b : Bool, (a ^^ !b)≠a ↔ b=false by decide) _ _
  · rw [writeHigh,hi,dispatch]
    exact (show ∀ a b : Bool, (a ^^ b)≠a ↔ b=true by decide) _ _

theorem Use.reverse (u : Use x j) (v : Use y j) (q : Rightmost y x (j-1)) :
    x j=y j ∧ dispatch x j≠dispatch y j ∧
    (writeLow x j ↔ writeHigh y j) ∧ (writeHigh x j ↔ writeLow y j) ∧
    (x j=false → output x j≠output y j) := by
  have e := q.2 j (by omega)
  have z : dispatch x j≠dispatch y j := by
    rw [u.address,v.address,e]
    exact (show ∀ a b c : Bool, b≠a → (a ^^ !c)≠(b ^^ !c) by decide) _ _ _ q.1
  rw [u.low,u.high,v.low,v.high,u.read,v.read,e]
  exact ⟨rfl,z,(show ∀ a b : Bool, a≠b → (a=false ↔ b=true) by decide) _ _ z,
    (show ∀ a b : Bool, a≠b → (a=true ↔ b=false) by decide) _ _ z,
    fun a => by simpa [a] using Ne.symm q.1⟩

theorem Use.high_bit (u : Use x j) (v : Use y j) (q : Rightmost y x (j-2)) :
    dispatch x j=dispatch y j ∧ (x j=true ↔ output x j≠output y j) := by
  rw [u.address,v.address,u.read,v.read,q.2 j (by omega),q.2 (j-1) (by omega)]
  cases x j
  · simp
  · simp [Ne.symm q.1]

def visitAt (base p : Nat) (s : Slot) (m : Nat) := base+p*m+s.get

theorem visit (h : Station (frame x base) j p s) (m : Nat) :
    Above (frame x (visitAt base p s m)) (frame (frame x base) s.get) j := by
  rw [visitAt,add,add]
  exact (later h.edge (fun _ _ => rfl) m).after _

/-- A diagnostic restoring just the first low write to stock reverses
all future destination choices, including the real changes on wires
two and three. Restoring just the first high write reverses exactly
those readouts addressed to the high cell. -/
theorem controls (h : Station (frame x base) j p s) (port : Port (frame x base) j s)
    (b : Diagonal.Blank x) (m : Nat)
    (lo : time x (j-1)≤visitAt base p s m) (hi : time x (j-2)≤visitAt base p s m) :
    let n := visitAt base p s m
    let q := frame x n
    let u := alternate x (j-1) (time x (j-1)) n
    let v := alternate x (j-2) (time x (j-2)) n
    Use q j ∧ Use u j ∧ Use v j ∧
    q j=u j ∧ dispatch q j≠dispatch u j ∧
    (writeLow q j ↔ writeHigh u j) ∧ (writeHigh q j ↔ writeLow u j) ∧
    (q j=false → output q j≠output u j) ∧
    dispatch q j=dispatch v j ∧ (q j=true ↔ output q j≠output v j) := by
  have same := visit h m
  have l := (first b _).persistent lo
  have r := (first b _).persistent hi
  have q := use h port same
  have u := use h port (y:=alternate x (j-1) _ _) (fun i e =>
    (l.2 i (by omega)).trans (same i e))
  have v := use h port (y:=alternate x (j-2) _ _) (fun i e =>
    (r.2 i (by omega)).trans (same i e))
  obtain ⟨a,c,d,e,f⟩ := q.reverse u l
  exact ⟨q,u,v,a,c,d,e,f,q.high_bit v r⟩

theorem alternating (h : Station (frame x base) j p s) (m : Nat) :
    frame x (visitAt base p s (m+1)) j=(!frame x (visitAt base p s m) j) := by
  simp only [visitAt,add]
  exact h.flip (fun _ _ => rfl) m

theorem ready (h : Station (frame x base) j p s) : ∃ m, ∀ u, m≤u →
    time x (j-1)≤visitAt base p s u ∧ time x (j-2)≤visitAt base p s u := by
  let m := time x (j-1)+time x (j-2)
  refine ⟨m,fun u e => ?_⟩
  have z : 1≤p := by have := h.enough;omega
  have := Nat.mul_le_mul_right u z
  unfold m at e
  unfold visitAt
  omega

end Rule30.Rotor.Fresh
