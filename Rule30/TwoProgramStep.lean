import Rule30.TwoProgram

/-!
The relation retains an actual prepared layout through both tests.
On a continuing exit it records the residual value and an unbounded
number of subsequent increments on the very same orbit.
-/
namespace Rule30.Two.Program
open Double.Live
open Double.Live.Route (alarm)
variable {Q : Type}

inductive Rel (p : Table Q) : Config (PC Q) → Row → Prop
  | x {q i j z} (h : Ready p q i j z) :
      Rel p ⟨.x q,i,j⟩ z
  | y {q i j z} (h : Ready p q (i+1) j z) :
      Rel p ⟨.y q,i,j⟩ (run z 57)
  | check {q j z} (h : Ready p q 0 j z) :
      Rel p ⟨.check q,0,j⟩ (run z 57)
  | less {q j z} (h : Ready p q 0 (j+1) z) (e : p.accept q .lt=false) (n : Nat) :
      Rel p ⟨.growX,n,j⟩ (run z (59+576*n))
  | equal {q z} (h : Ready p q 0 0 z) (e : p.accept q .eq=false) (n : Nat) :
      Rel p ⟨.growX,n,0⟩ (run z (251+576*n))
  | greater {q i z} (h : Ready p q (i+1) 0 z) (e : p.accept q .gt=false) (n : Nat) :
      Rel p ⟨.growY,i,n⟩ (run z (443+576*n))
  | stop {i j z} (h : alarm.fires z) : Rel p ⟨.stop,i,j⟩ z

/-- The two decrement branches consult a single raw bit each.
The controller supplies the exit table just as in the source program. -/
def follow (p : Table Q) (pc : PC Q) (z : Row) : PC Q × Nat :=
  match pc with
  | .x q => (if z (-121) then .check q else .y q,57)
  | .y q =>
    if z (-2) then (if p.accept q .gt then .stop else .growY,386)
    else (.x (p.next q),519)
  | .check q =>
    if z (-2) then (if p.accept q .eq then .stop else .growX,194)
    else (if p.accept q .lt then .stop else .growX,2)
  | .growX => (.growX,576)
  | .growY => (.growY,576)
  | .stop => (.stop,0)

def Next (p : Table Q) (s : Config (PC Q)) (z : Row) (u : PC Q × Nat) :=
  u.1=(step (program p) s).pc ∧ 0<u.2 ∧
  Rel p (step (program p) s) (run z u.2) ∧
  ∀ t<u.2, ¬alarm.fires (run z t)

variable {p : Table Q} {q : Q} {i j : Nat} {s : Config (PC Q)} {z : Row}

theorem live (h : Rel p s z) :
    match program p s.pc with
    | .decX _ _ => z (-121)=decide (s.x=0)
    | .decY _ _ => z (-2)=decide (s.y=0)
    | _ => True := by
  cases h with
  | x a => exact a.xzero
  | y a | check a => exact a.yzero
  | _ => trivial

private theorem testX (h : Ready p q i j z) :
    Next p ⟨.x q,i,j⟩ z (follow p (.x q) z) := by
  rw [follow,h.xzero]
  have silent (t : Nat) (l : t<57) := h.quiet (t:=t) (by omega)
  cases i with
  | zero => exact ⟨rfl,show 0<57 by decide,.check h,silent⟩
  | succ k =>
    simp only [decide_eq_false (Nat.succ_ne_zero k),decide_false,Bool.false_eq_true,if_false,
      Next,step,program,Nat.succ_ne_zero k,Nat.add_one_sub_one]
    exact ⟨trivial,by decide,.y h,silent⟩

private theorem testY (h : Ready p q (i+1) j z) :
    Next p ⟨.y q,i,j⟩ (run z 57) (follow p (.y q) (run z 57)) := by
  rw [follow,h.yzero]
  cases j with
  | succ j =>
    simp only [decide_eq_false (Nat.succ_ne_zero j),decide_false,Bool.false_eq_true,if_false,
      Next,step,program,Nat.succ_ne_zero j,Nat.add_one_sub_one]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add]
      exact .x (reset h).1
    intro t l
    rw [← run_add]
    exact (reset h).2 _ (by omega)
  | zero =>
    simp only [decide_true,if_true,Next,step,program]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add]
      split
      · exact .stop ((h.gt _).mpr ⟨rfl,‹_›⟩)
      exact .greater h (Bool.eq_false_iff.mpr ‹_›) 0
    intro t l
    rw [← run_add,h.gt];omega

private theorem check (h : Ready p q 0 j z) :
    Next p ⟨.check q,0,j⟩ (run z 57) (follow p (.check q) (run z 57)) := by
  rw [follow,h.yzero]
  cases j with
  | succ j =>
    simp only [decide_eq_false (Nat.succ_ne_zero j),decide_false,Bool.false_eq_true,if_false,
      Next,step,program,Nat.succ_ne_zero j,Nat.add_one_sub_one]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add]
      split
      · exact .stop ((h.lt _).mpr ⟨rfl,‹_›⟩)
      exact .less h (Bool.eq_false_iff.mpr ‹_›) 0
    intro t l
    rw [← run_add,h.lt];omega
  | zero =>
    simp only [decide_true,if_true,Next,step,program]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add]
      split
      · exact .stop ((h.eq _).mpr ⟨rfl,‹_›⟩)
      exact .equal h (Bool.eq_false_iff.mpr ‹_›) 0
    intro t l
    rw [← run_add,h.eq];omega

theorem instruction (h : Rel p s z) (l : ¬stopped (program p) s) :
    Next p s z (follow p s.pc z) := by
  cases h with
  | x a => exact testX a
  | y a => exact testY a
  | check a => exact check a
  | stop _ => exact False.elim (l rfl)
  | less a e n =>
    simp only [Next,step,program,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,show 59+576*n+576=59+576*(n+1) by omega]
      exact .less a e (n+1)
    intro t _
    rw [← run_add,a.lt,e];simp
  | equal a e n =>
    simp only [Next,step,program,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,show 251+576*n+576=251+576*(n+1) by omega]
      exact .equal a e (n+1)
    intro t _
    rw [← run_add,a.eq,e];simp
  | greater a e n =>
    simp only [Next,step,program,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,show 443+576*n+576=443+576*(n+1) by omega]
      exact .greater a e (n+1)
    intro t _
    rw [← run_add,a.gt,e];simp

theorem halt_signal (h : Rel p s z) (l : stopped (program p) s) : alarm.fires z := by
  cases h with
  | stop a => exact a
  | _ => contradiction

def simulation (p : Table Q) : Realizes (program p) alarm where
  Rel := Rel p
  finish h l := ⟨0,halt_signal h l⟩
  advance h l := by
    obtain ⟨_,a,b,c⟩ := instruction h l
    exact ⟨_,a,b,c⟩

end Rule30.Two.Program
