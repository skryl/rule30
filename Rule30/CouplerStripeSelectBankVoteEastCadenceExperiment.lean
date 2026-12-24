import Rule30.CouplerStripeSelectBankVoteEastCadenceRepeat

/-! One terminal context works simultaneously for all
answer words, all marker indices and both values of an independent
terminal payload. The chosen cadence does not vary with the data. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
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

structure Experiment (x z : Row) (j s r n : Nat) (q : Point) : Prop where
  final : Pick x s (r+n) q
  reference : Bridge.Reference z x q (tick s (r+n+1)) (2*n)
  physical : ∀y,Shared (Depth.slot q.slot+1) y x → ∀k,k≤2*n → Bridge.Diff y z j q k →
    Pick y s (r+n+1) (destination q k)
  free : ∀w b,∃y,Run x y z j s r (r+n) n q w (Index.priority w (Bridge.output z j q) (2*n)) b
  each : ∀k,k≤2*n → ∀b,∃w y,Run x y z j s r (r+n) n q w k b
  full : ∀b,∃y,Run x y z j s r (r+n) n q (Bridge.output z j q) (2*n) b ∧
    Bridge.output y j (destination q (2*n)) 0=(!b)

variable {x y z : Row} {j s r m n k : Nat} {q : Point} {w : Nat → Bool} {b : Bool}

theorem experiment (h : Seed x j) (c : Clock x s) (v : Room s j r (r+n) n) :
    ∃q z,Experiment x z j s r n q := by
  obtain ⟨q,a⟩ := choose h c (r+n)
  obtain ⟨z,_,f⟩ := Bridge.reference x q (tick s (r+n+1)) (2*n)
  let ref := Bridge.output z j q
  have free (w : Nat → Bool) (b : Bool) :
      ∃y,Run x y z j s r (r+n) n q w (Index.priority w ref (2*n)) b := by
    obtain ⟨y,u⟩ := load x j s (r+n) n q w ref b
    exact ⟨y,execute h c a v (by omega) f u (Index.winner ..)⟩
  refine ⟨q,z,a,f,fun _ u _ l d => target h a u f l d,free,?_,?_⟩
  · intro k l b
    obtain ⟨w,e⟩ := Index.all ref l
    obtain ⟨y,g⟩ := free w b
    rw [e] at g
    exact ⟨w,y,g⟩
  intro b
  obtain ⟨y,g⟩ := free ref b
  have e : Index.Match ref ref (2*n) := fun _ _ => rfl
  rw [(Index.equal g.first).mpr e] at g
  exact ⟨y,g,g.terminal e⟩

theorem literal (f : Bridge.Reference z x q (tick s (m+1)) (2*n))
    (u : Run x y z j s r m n q w k b) :
    Shared (place q k+1) y z ∧ y (place q k)≠z (place q k) := by
  have a : Shared (Depth.slot q.slot+1) y z :=
    fun i l => (Flow.outside u.initial.patch i l).trans (f.1 i l).symm
  obtain ⟨v,d⟩ := differences u.initial u.first
  have e := (Bridge.before a j k).mp v
  refine ⟨e,?_⟩
  intro b
  apply d
  apply (Bridge.sameOutput e j 0).mpr
  rw [Switch.Register.start,Switch.Register.start,b]

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
