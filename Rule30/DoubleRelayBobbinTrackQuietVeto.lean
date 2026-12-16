import Rule30.DoubleRelayBobbinTrackQuietPort

/-! A counterfactual on the actual orbit. Change one cell at the
appointment and continue Rule 30. Both the very next head sample and
the five-zero alarm at the fixed site invert. No other cell at the
intervention tick is reset. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word line)
open Solo
set_option Elab.async false

def edit (y : Row) (t n s : Nat) : Row :=
  if s<t then run y s else run (Beam.veto y t (Gate.port t n)) (s-t)

theorem edge (x : Row) (t : Nat) (j : Int) : Rightmost (Beam.veto x t j) (run x t) j := by
  constructor
  · simp [Beam.veto]
  intro i h
  simp [Beam.veto,show i≠j by omega]

private theorem bool_flip {a b : Bool} (h : a≠b) : a= !b := by
  cases a <;> cases b <;> simp_all

theorem head_flip (y : Row) (t n : Nat) :
    edit y t n (t+1) (Gate.port t n+1)= !run y (t+1) (Gate.port t n+1) := by
  rw [edit,if_neg (by omega),Nat.add_sub_cancel_left,run_add]
  exact bool_flip ((edge y t (Gate.port t n)).after 1).1

private def alt (x : Row) (t n : Nat) := Beam.veto x 0 (Gate.entry t n)

private theorem split (x : Row) (t n : Nat) :
    Rightmost (run (alt x t n) t) (run x t) (Gate.port t n) := by
  have h := (edge x 0 (Gate.entry t n)).after t
  rw [run,Gate.entry,Int.sub_add_cancel] at h
  exact h

private theorem compare (x : Row) (t n : Nat) :
    run (Gate.stage t n (alt x t n)) t=
      Beam.veto (Gate.stage t n x) t (Gate.port t n) := by
  funext i
  rw [Beam.veto,Gate.restore,Gate.restore]
  by_cases e : i=Gate.port t n
  · rw [if_pos e,Gate.fixed _ _ _ _ (by omega),Gate.fixed _ _ _ _ (by omega),e]
    exact bool_flip (split x t n).1
  rw [if_neg e]
  by_cases h : i<Gate.port t n
  · rw [Gate.dock,Gate.dock,if_pos h,if_pos h]
  rw [Gate.fixed _ _ _ _ (by omega),Gate.fixed _ _ _ _ (by omega)]
  exact (split x t n).2 _ (by omega)

theorem transfer (x : Row) (t n : Nat) :
    (fun s => edit (Gate.stage t n x) t n s 73)=
    Welcome.line (Gate.stage t n (alt x t n)) := by
  funext s
  rw [edit]
  split
  next l =>
    change Welcome.line (Gate.stage t n x) s=_
    rw [Welcome.before _ _ _ _ (by omega),Welcome.before _ _ _ _ (by omega)]
  next l =>
    rw [←compare,←run_add,Nat.add_sub_of_le (by omega)]
    rfl

theorem flips (x : Row) (t n : Nat) :
    (∃s,Welcome.five (fun u => edit (Dock.install t n x) t n u 73) s) ↔
    ¬Welcome.seen (Dock.install t n x) := by
  rw [Dock.blind,transfer]
  change Welcome.seen (Gate.stage t n (alt x t n)) ↔ _
  rw [(Welcome.selected ..).2.2.1,(Welcome.selected ..).2.2.1,
    bool_flip (split x t n).1]
  simp

theorem causal (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat) :
    let y := place p w r k n
    let a := lead p w r k
    let i := Gate.port a n+1
    run y (a+1) i=(line p w k).headD false ∧
    edit y a n (a+1) i= !(line p w k).headD false ∧
    (Welcome.seen y ↔ (line p w k).headD false=true) ∧
    ((∃s,Welcome.five (fun u => edit y a n u 73) s) ↔ (line p w k).headD false=false) := by
  let a := lead p w r k
  have h := contacts w k a n (a+1) k (Nat.le_refl _)
  rw [show position k (a+1)+shift k a n=Gate.port a n+1 by
    unfold position shift Gate.entry;omega] at h
  have b : ray (board w) k (a+1)=(line p w k).headD false := by
    unfold a
    rw [ahead]
    exact retry_bits ..
  rw [b] at h
  have d := (station w k n p r).2.1
  dsimp only [place,put,a] at d h ⊢
  rw [head_flip,h,flips,d]
  simp

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Port
