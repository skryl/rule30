import Rule30.CouplerStripeSelectBankVoteEastRelayTranslate

/-! For any prefix length both conversions are inverses,
on all words. The prefix maps are defined by finite source and
receiver replays. They give a precise decoding invariant. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

variable {n i : Nat} {p q : Point}

theorem receiveRestore (x : Row) (j : Nat) (l : p.slot<q.slot) (a : Nat → Bool) (b : i<n) :
    convert x j p q n (restore x j p q n a) i=a i := by
  obtain ⟨f,g⟩ := Index.compiled x j q a n
  exact (convertCorrect l (Flow.outside f) j b).trans (g _ b)

theorem restoreReceive (x : Row) (j : Nat) (l : p.slot<q.slot) (a : Nat → Bool) (b : i<n) :
    restore x j p q n (convert x j p q n a) i=a i := by
  let v := join x j p q a
  let y := Index.pack x j p v (gap p q+n)
  obtain ⟨f,g⟩ := Index.compiled x j p v (gap p q+n)
  have e : Before y x j p (gap p q) := by
    intro k u
    rw [g k (by omega)]
    exact if_pos u
  have z := (Bridge.before (p:=p) (Flow.outside f) j _).mp e
  rw [show place p (gap p q)=Depth.slot q.slot by simpa [place,Flow.site] using sameSite l 0] at z
  have u : tailWord y j p q i=a i := by
    rw [tailWord,g _ (by omega)]
    unfold v join
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  exact (restoreCorrect l z j b).trans u

theorem packEqual (x : Row) (j : Nat) (p : Point) {a b : Nat → Bool}
    (h : ∀k : Nat,k<n → a k=b k) :
    Index.pack x j p a n=Index.pack x j p b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Index.pack,Index.pack,ih (fun _ l => h _ (by omega)),h n (by omega)]

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
