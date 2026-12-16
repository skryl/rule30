import Rule30.TrackChimeFrostFlightRibbonInput

/-! The two extra moving cells to the west of the alternating
interval oscillate in phase. Site zero first changes at the
required absolute age, for both possible initial polarities. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def voltage (w : Word) (t : Nat) (i : Int) :=
  if t%2=1 ∧ i<top w then !row w i else row w i

theorem mask (w : Word) (t : Nat) (i : Int) (l : edge w-2≤i) :
    (voltage w t (i+1) || voltage w t (i+2))=decide (i<top w) := by
  have := shape w
  unfold voltage row top
  apply Bool.eq_iff_iff.mpr
  split <;> split <;> simp <;> omega

theorem forward (x : Row) (t : Nat) (i : Int) :
    Ruler.frame x (t+1) i =
      (Ruler.frame x t i ^^ (Ruler.frame x t (i+1) || Ruler.frame x t (i+2))) := by
  unfold Ruler.frame
  rw [run,Rule30.step,localRule]
  congr 3 <;> omega

theorem band (w : Word) (t : Nat) (i : Int) (l : edge w-2≤i) :
    Ruler.frame (row w) t i=voltage w t i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,voltage,if_neg (by omega)]
  | succ t ih =>
    rw [forward,ih i l,ih _ (by omega),ih _ (by omega),mask _ _ _ l]
    unfold voltage
    by_cases v : i<top w
    · rw [decide_eq_true v,Bool.xor_true]
      split <;> split <;> first | rfl | omega | exact Bool.not_not _
    rw [decide_eq_false v,Bool.xor_false,if_neg (by omega),if_neg (by omega)]

def Wake (x : Row) (t : Nat) :=
  run x t 0≠x 0 ∧ ∀s,s<t → run x s 0=x 0

theorem atCenter (w : Word) (t : Nat) (l : t≤age w) :
    run (row w) t 0≠row w 0 ↔ t=age w := by
  have e : edge w-2≤ -(t:Int) := by unfold edge;omega
  have y := band w t _ e
  rw [Ruler.frame,show -(t:Int)+↑t=0 by omega] at y
  rw [y,voltage]
  rcases shape w with ⟨rfl,_⟩|⟨p,q⟩
  · have : age []=1 := rfl
    have : t=0 ∨ t=1 := by omega
    rcases this with rfl|rfl <;> decide
  have r : row w 0=true := by unfold row;apply decide_eq_true;omega
  rw [r]
  unfold row top
  have a : edge w=2-↑(age w) := rfl
  split <;> simp only [Bool.not_eq_true',ne_eq,decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem awake (w : Word) (t : Nat) : Wake (row w) t ↔ t=age w := by
  constructor
  · intro h
    by_cases y : t≤age w
    · exact (atCenter _ _ y).mp h.1
    exact False.elim (((atCenter w _ (Nat.le_refl _)).mpr rfl) (h.2 _ (by omega)))
  rintro rfl
  refine ⟨(atCenter _ _ (Nat.le_refl _)).mpr rfl,fun s l => ?_⟩
  exact Classical.byContradiction (fun e => Nat.ne_of_lt l ((atCenter _ _ (by omega)).mp e))

theorem highBefore {w : Word} (h : w≠[]) {t : Nat} (l : t<age w) :
    run (row w) t 0=true := by
  rw [((awake w _).mpr rfl).2 _ l]
  rcases shape w with ⟨rfl,_⟩|p
  · contradiction
  unfold row
  apply decide_eq_true;omega

end Rule30.TrackChime.Frost.Flight.Ribbon
