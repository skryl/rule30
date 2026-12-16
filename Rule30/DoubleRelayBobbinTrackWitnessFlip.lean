import Rule30.DoubleRelayBobbinTrackWitnessAperture

/-! A one-bit edit on the same stationary column cuts the entire original reporting calendar in two. Its position within the command stream determines exactly which original positives survive. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Retry.Sparse (cursor tick Agrees)

/-- Flip precisely site zero at tick d and then resume ordinary
Rule 30 evolution without further interventions. -/
def flip (x : Row) : Row := fun i => if i=0 then !(x 0) else x i

def edited (x : Row) (d t : Nat) :=
  if t<d then run x t else run (flip (run x d)) (t-d)

def stream (x : Row) (d : Nat) : Column := fun t => edited x d t 0

theorem changed (x : Row) (d : Nat) :
    (∀i,edited x d d i≠run x d i ↔ i=0) ∧
    (∀t<d,stream x d t=column x t) ∧ stream x d d≠column x d := by
  refine ⟨?_,fun t l => by simp [stream,edited,l,column],?_⟩
  · intro i
    by_cases e : i=0 <;> simp [edited,flip,run,e]
  simp [stream,edited,flip,run,column]

theorem eastward (x : Row) {d t : Nat} (l : d≤t) :
    edited x d t (↑t-↑d)≠run x t (↑t-↑d) := by
  have e : Rightmost (flip (run x d)) (run x d) 0 :=
    ⟨by simp [flip],fun i h => by simp [flip,show i≠0 by omega]⟩
  have b := (Ruler.front e (t-d)).1
  rw [Ruler.frame,Ruler.frame,←run_add,Nat.add_sub_of_le l,show
      (0:Int)+↑(t-d:Nat)=↑t-↑d by omega] at b
  rwa [edited,if_neg (by omega)]

variable {p : CTS.Program} {g i n m t : Nat} {C D : Column} {w : Word}

theorem prior (e : ∀k<apertureAt p g i,C k=D k) (l : n<i) :
    Agrees p g C D n := by
  apply window
  intro k z
  apply e
  apply Nat.lt_of_le_of_lt z
  unfold last tick apertureAt
  exact Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _

theorem before_cursor (e : ∀k<apertureAt p g i,C k=D k) (l : n≤i) :
    cursor p g m C n=cursor p g m D n := by
  cases n with
  | zero => rfl
  | succ n =>
    have z := prior e (show n<i by omega)
    have h := z n (Nat.le_refl _)
    rw [Retry.Sparse.cursor,Retry.Sparse.cursor,Retry.Sparse.cursor_sparse _ _ _ _ z]
    simp only [Retry.Sparse.only_two p g h.1 h.2]

theorem retained (q : p.size=8)
    (a : ring p g (column (field p g w)) t=true) (u : w.length<i)
    (e : ∀k<apertureAt p g i,D k=column (field p g w) k)
    (l : rank p t≤i) : ring p g D t=true := by
  have z := (on_field q).mp a
  have b := before_cursor (m:=w.length) e l
  have f := Locator.Probe.sparse (covers (Nat.le_refl _) (prior e u))
  simp only [ring,test,z.2.2.1,b,f] at a ⊢
  exact a

theorem cutoff (q : p.size=8)
    (a : ring p g (column (field p g w)) t=true) (u : w.length<i) :
    ring p g (stream (field p g w) (apertureAt p g i)) t=true ↔ rank p t≤i := by
  obtain ⟨_,e,b⟩ := changed (field p g w) (apertureAt p g i)
  constructor
  · intro z
    apply Nat.le_of_not_gt
    intro bad
    exact Bool.false_ne_true ((suppress q a (D:=stream _ _) (i:=i) b bad).symm.trans z)
  exact retained q a u e

end Rule30.DoubleRelay.Bobbin.Track.Witness
