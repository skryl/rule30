import Rule30.TwoProgramInput

/-!
A second observer forgets the phase and table entirely. At the start
of a test read one zero cell. At a comparison exit read one cell of
the arriving word to distinguish halt from growth. These two readings
need no knowledge of the numerical values or the control graph.
-/
namespace Rule30.Two.Program
open Double.Live
open Double.Live.Route (alarm comparison coincidence)
variable {Q : Type} {p : Table Q} {q : Q} {i j : Nat} {z : Row}

theorem Ready.less (h : Ready p q 0 (j+1) z) :
    comparison (run z 59) ∧ run z 59 (-126)=(!p.accept q .lt) := by
  have e := coincidence h 0 rfl (decide_eq_true (by omega : 1≤j+1)) rfl rfl
  exact e

theorem Ready.equal (h : Ready p q 0 0 z) :
    comparison (run z 251) ∧ run z 251 (-126)=(!p.accept q .eq) :=
  coincidence h 3 rfl rfl rfl rfl

theorem Ready.greater (h : Ready p q (i+1) 0 z) :
    comparison (run z 443) ∧ run z 443 (-126)=(!p.accept q .gt) := by
  have e := coincidence h 6 (decide_eq_true (by omega : 1≤i+1)) rfl rfl rfl
  refine ⟨e.1,e.2.trans ?_⟩
  change (!(unary (i+1) 0 && p.accept q .gt))=_
  simp [unary]

/-- Flatten labels, retaining only the instruction type. -/
def kind : PC Q → PC Unit
  | .x _ => .x ()
  | .y _ => .y ()
  | .check _ => .check ()
  | .growX => .growX
  | .growY => .growY
  | .stop => .stop

def delay (pc : PC Unit) (z : Row) : Nat :=
  match pc with
  | .x _ => 57
  | .y _ => if z (-2) then 386 else 519
  | .check _ => if z (-2) then 194 else 2
  | .growX | .growY => 576
  | .stop => 0

/-- The last argument is sampled only after the delay. -/
def observe (pc : PC Unit) (z endRow : Row) : PC Unit :=
  match pc with
  | .x _ => if z (-121) then .check () else .y ()
  | .y _ => if z (-2) then (if endRow (-126) then .growY else .stop) else .x ()
  | .check _ => if endRow (-126) then .growX else .stop
  | _ => pc

theorem observer {s : Config (PC Q)} (h : Rel p s z) :
    let k := delay (kind s.pc) z
    k=(follow p s.pc z).2 ∧
    observe (kind s.pc) z (run z k)=kind (follow p s.pc z).1 := by
  cases h with
  | x a =>
    simp only [delay,kind,follow,observe]
    split <;> exact ⟨trivial,by first | rfl | trivial⟩
  | @y q i j z a =>
    simp only [delay,kind,follow,observe,a.yzero]
    cases j with
    | zero =>
      simp only [decide_true,if_true,← run_add,show 57+386=443 by decide,a.greater.2]
      cases p.accept q .gt <;> exact ⟨trivial,by first | rfl | trivial⟩
    | succ j =>
      simp only [Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false,kind]
      exact ⟨trivial,by first | rfl | trivial⟩
  | @check q j z a =>
    simp only [delay,kind,follow,observe,a.yzero]
    cases j with
    | zero =>
      simp only [decide_true,if_true,← run_add,show 57+194=251 by decide,a.equal.2]
      cases p.accept q .eq <;> exact ⟨trivial,by first | rfl | trivial⟩
    | succ j =>
      simp only [Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false,← run_add,
        show 57+2=59 by decide,a.less.2]
      cases p.accept q .lt <;> exact ⟨trivial,by first | rfl | trivial⟩
  | _ => exact ⟨rfl,rfl⟩

theorem visible {s : Config (PC Q)} (h : Rel p s z) (a : ¬stopped (program p) s) :
    let k := delay (kind s.pc) z
    0<k ∧ Rel p (step (program p) s) (run z k) ∧
    observe (kind s.pc) z (run z k)=kind (step (program p) s).pc ∧
    ∀ t<k, ¬alarm.fires (run z t) := by
  obtain ⟨r,b,c,d⟩ := instruction h a
  obtain ⟨e,f⟩ := observer h
  exact ⟨e.symm ▸ b,e.symm ▸ c,f.trans (congrArg kind r),e.symm ▸ d⟩

end Rule30.Two.Program
