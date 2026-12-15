import Rule30.TransitSpoolMachine

/-!
A separated one gives every instruction boundary a distinct visible
east word. Before the last date, it has no access to the receiver.
All markers use the ordinary moving frame, at every tick.
-/
namespace Rule30.Transit.Spool.Table
open Ruler (frame)

variable {k n i t w v : Nat} {x : Row} (s : Table k n)

/-- The visible test is finite, unlike agreement on the half-line. -/
def Mark (w i : Nat) (x : Row) :=
  ∀ j : Int, 0≤j → j<s.width → x j=s.program w i j

theorem exactMark (b : Blank x s.width) :
    s.Mark w i x ↔ s.Ready w i x := by
  constructor
  · intro h j l
    by_cases a : j<s.width
    · exact h j l a
    rw [b j (by omega),program,((s.blank _).keep _) j (by omega)]
  exact fun h j l _ => h j l

theorem leading (w t : Nat) (j : Int) (a : (s.height:Int)≤j)
    (b : j+2*↑t≤2*↑s.height) :
    frame (s.cut w) t j=decide (j+2*↑t=2*↑s.height) := by
  induction t generalizing j with
  | zero => simp [Ruler.origin,cut,show ¬j<s.height by omega]
  | succ t ih =>
    have h (x : Row) : frame x (t+1) j=
        localRule (frame x t j) (frame x t (j+1)) (frame x t (j+2)) := by
      rw [frame,run,step,frame,frame,frame]
      congr 2 <;> omega
    rw [h,ih _ a (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      decide_eq_false (by omega),decide_eq_false (by omega),localRule,
      Bool.false_or,Bool.false_xor]
    exact decide_eq_decide.mpr (by omega)

theorem distinct {j : Nat} (a : i<j) (b : j≤n) :
    ¬(s.Mark v i x ∧ s.Mark w j x) := by
  rintro ⟨p,q⟩
  let r : Int := 2*↑s.height-2*↑(s.date j)
  have l := s.increase a b
  have ad := s.progress b (Nat.le_refl _)
  have e : ↑s.height≤r := by unfold r height;omega
  have m : 0≤r := by omega
  have z : r<s.width := by unfold r width;omega
  have f := (p r m z).symm.trans (q r m z)
  rw [program,program,s.leading _ _ _ e (by unfold r;omega),
    s.leading _ _ _ e (by unfold r;omega),decide_eq_false (by unfold r;omega),
    decide_eq_true (by unfold r;omega)] at f
  contradiction

theorem reached (l : i≤n) (h : s.Ready w 0 x) :
    s.Ready w i (frame x (s.tick i)) := by
  intro j g
  rw [Ruler.same h _ j g,program,program,← Ruler.add,s.sum l]

end Rule30.Transit.Spool.Table
