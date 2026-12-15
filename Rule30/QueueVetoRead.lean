import Rule30.QueueVetoClock

/-! Track the same generated read in both compiled tapes even though
only one of them reaches a marked configuration. -/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)


theorem transfer (q : Target) (j n : Nat) (w : Word)
    (h : ∀ i<n, ¬q.marked (after (Seal.state q j w) i))
    (e : (after (Seal.state q j w) n).tape≠[]) :
    after (Siren.packet q j (Siren.plain w)) (4*n) =
      Siren.packet q (j+n) (Siren.plain (after (Seal.state q j w) n).tape) := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil =>
      rw [Siren.freeze (show (Seal.state q j []).tape=[] from rfl)] at e
      exact False.elim (e rfl)
    | cons b w =>
      have g : ¬q.marked (Seal.state q j (b::w)) := h 0 (by omega)
      have k : ∀ i<n, ¬q.marked (after (Seal.state q (j+1) (w++Bell.emit q j b)) i) := by
        rw [←Seal.consume]
        exact fun i a => h (i+1) (by omega)
      have d : (after (Seal.state q (j+1) (w++Bell.emit q j b)) n).tape≠[] := by
        rw [←Seal.consume];exact e
      rw [show j+(n+1)=j+1+n by omega,show 4*(n+1)=4+4*n by omega,
        Siren.add _ 4,Siren.regular _ _ _ _ g,ih _ _ k d]
      rw [←Seal.consume]
      rfl

def count (r s : Nat) := 4*trial r s

theorem head (r s : Nat) (b : Bool) :
    after (Siren.start p (tape r s b)) (count r s) =
      Siren.packet p (trial r s) (Siren.plain (b::live)) := by
  have a := prior r s b
  unfold start Start at a
  rw [Seal.begin] at a
  rw [Siren.source,count,transfer _ _ _ _ a.earlier (by rw [a.done];exact List.cons_ne_nil _ _),Nat.zero_add,a.done]
  rfl

end Rule30.QueueVeto
