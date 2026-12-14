import Rule30.WatchHeadPipe
import Rule30.Ruler

/-!
The same controller accepts every choice of the five high bits and
the two lower bits. All seven are literal cells. All rays below −2
are unrestricted. Every step restores the entire higher suffix.
-/
namespace Rule30.HeadPipe
open Ruler (frame add origin)
open Quad.Compact (Suffix)

def observe (x : Row) : State := ⟨x 4,x 3,x 2,x 1,x 0,x (-1),x (-2)⟩

def Ready (x : Row) := ∀ j≥5, x j=(64*key).testBit (j+2).toNat

def row (s : State) : Row := fun j =>
  if j< -2 then false else (packed s).testBit (j+2).toNat

variable {s : State} {x : Row}

private theorem low (s : State) :
    flags (packed s)=s := by
  obtain ⟨a,y,z,u,v,r,t⟩ := s
  decide +revert +kernel

private theorem high (s : State) :
    packed s >>> 7=(64*key) >>> 7 := by
  obtain ⟨a,y,z,u,v,r,t⟩ := s
  decide +revert +kernel

private theorem upper (s : State) (i : Nat) (p : 7≤i) :
    (packed s).testBit i=(64*key).testBit i := by
  rw [←Nat.add_sub_of_le p,←Nat.testBit_shiftRight,high,Nat.testBit_shiftRight]

theorem install (h : Suffix x (-2) (packed s)) :
    Ready x ∧ observe x=s := by
  constructor
  · intro j l
    rw [←upper s _ (by omega),h,show -2+↑(j+2).toNat=j by omega]
  have eq : flags (packed s)=observe x := by
    rw [flags,observe,h,h,h,h,h,h,h]
    rfl
  exact eq.symm.trans (low s)

theorem Ready.suffix (h : Ready x) : Suffix x (-2) (packed (observe x)) := by
  intro i
  by_cases p : i<7
  · have z := low (observe x)
    have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact congrArg State.t z
    · exact congrArg State.r z
    · exact congrArg State.v z
    · exact congrArg State.u z
    · exact congrArg State.z z
    · exact congrArg State.y z
    · exact congrArg State.a z
  rw [upper _ _ (by omega),h _ (by omega),show (-2+↑i+2:Int).toNat=i by omega]

theorem load (s : State) : Ready (row s) ∧ observe (row s)=s := by
  apply install
  intro i
  rw [row,if_neg (by omega),show (-2+↑i+2:Int).toNat=i by omega]

theorem finite (s : State) (j : Int) (out : j< -2 ∨ 50<j) :
    row s j=false := by
  rw [row]
  split
  · rfl
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size s)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Ready.step (h : Ready x) :
    Ready (frame x 512) ∧ observe (frame x 512)=advance (observe x) := by
  apply install
  intro i
  rw [←transition,h.suffix.after,frame,show -2+↑(512:Nat)+↑i= -2+↑i+↑(512:Nat) by omega]

theorem Ready.forever (h : Ready x) (n : Nat) :
    Ready (frame x (512*n)) ∧ observe (frame x (512*n))=turn (observe x) n := by
  induction n with
  | zero => rw [Nat.mul_zero,turn,origin];exact ⟨h,rfl⟩
  | succ n ih => rw [Nat.mul_succ,add,turn,←ih.2];exact ih.1.step

def firstSite (a : Bool) : Int := if a then 2 else 3
def secondSite (b : Bool) : Int := if b then 1 else 0

theorem Ready.move (h : Ready x) :
    let y := frame x 512
    let j := firstSite (x 4)
    let k := firstSite (!x 4)
    let p := secondSite (x k)
    let q := secondSite (!x k)
    y 4=(!x 4) ∧ y j=(!x j) ∧ y k=x k ∧ y p=(!x p) ∧ y q=x q := by
  have z := h.step.2
  simp only [advance,observe,State.mk.injEq] at z
  obtain ⟨a,b,c,d,e,_⟩ := z
  refine ⟨a,?_⟩
  cases w : x 4 <;> cases p : x 2 <;> cases q : x 3 <;>
    simp [firstSite,secondSite,a,b,c,d,e,w,p,q]

/-- At every handover the *new* value in the just-written first
record chooses a write in the independent second pair. -/
theorem Ready.consume (h : Ready x) :
    let y := frame x 512
    let z := frame y 512
    let j := firstSite (x 4)
    let k := firstSite (!x 4)
    let p := secondSite (y j)
    let q := secondSite (!y j)
    y j=(!x j) ∧ y k=x k ∧ z p=(!y p) ∧ z q=y q := by
  have e := h.move
  have w := h.step.1.move
  dsimp only at e w ⊢
  rw [e.1,Bool.not_not] at w
  exact ⟨e.2.1,e.2.2.1,w.2.2.2⟩

end Rule30.HeadPipe
