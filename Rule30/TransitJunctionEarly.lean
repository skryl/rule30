import Rule30.TransitPanelCoverage

/-!
Even the first three entries in a port have later copies in its
load window. The selected load is therefore strictly after the
crossing of D, also when the port starts exactly at the crossing of A.
-/
namespace Rule30.Transit.Junction
open Panel Panel.Packed

/-- Each 16-bit field is an index into the trace, checked below. -/
private def later (r t : Nat) : Nat :=
  (0x23d81bb212081ef61b9e1fae23c220282454203a245421ca1f5223c017741fb217ac2448216423ae248a1f7220ba23d61c261f7620dc1f9219ac24561690228418e91e8d24b91ef524811a5b1543215d24a31e9d24c32467201523bb2399244724811c67241d21151cf52469227b224d1fad20931fa1235d248b23a51ca31acf223620e81f5a1ef423c21d86162623842236170c239c24661a6e1e521bbe1c34235c2472250a21d023821e10247e1c4418fc1ab42416243424fa1bb0211a1f2c >>> (16*(32*t+r))) &&& 65535

private def Copy (r t u : Nat) :=
  3≤u ∧ u<cut ∧
  bit (A false) r t=bit (A false) r u ∧
  bit (B false false) r t=bit (B false false) r u ∧
  bit (B true false) r t=bit (B true false) r u ∧
  bit (D false false false) r t=bit (D false false false) r u ∧
  bit (D false false true) r t=bit (D false false true) r u ∧
  bit (D false true false) r t=bit (D false true false) r u ∧
  bit (D false true true) r t=bit (D false true true) r u ∧
  bit (D true false false) r t=bit (D true false false) r u ∧
  bit (D true false true) r t=bit (D true false true) r u ∧
  bit (D true true false) r t=bit (D true true false) r u ∧
  bit (D true true true) r t=bit (D true true true) r u
private instance (r t u : Nat) : Decidable (Copy r t u) := by
  unfold Copy
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem check : ∀ r : Fin 32, ∀ t : Fin 3,
    Copy r.val t.val (later r.val t.val) := by decide +kernel

private theorem latest {r w t n : Nat} (u : t<n) (h : bit w r t=true) :
    t≤find w r 0 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [find]
    split
    · omega
    next miss =>
      have a : t≠0+n := fun v => miss (v ▸ h)
      exact ih (by omega)

private theorem band (a b r t : Nat) :
    bit (a &&& b) r t=(bit a r t && bit b r t) := Nat.testBit_and a b _

theorem delay (q : Code) {r : Nat} (hr : r<32) : 3≤q.early r := by
  apply Classical.byContradiction
  intro h
  let t := q.early r
  have ht : t<3 := Nat.lt_of_not_ge h
  let u := later r t
  have v : Copy r t u := check ⟨r,hr⟩ ⟨t,ht⟩
  obtain ⟨lo,hi,a,b,c,d,e,g,k,l,m,o,p⟩ := v
  have same : bit q.wave r t=bit q.wave r u := by
    have one : t<ticks := by unfold ticks;omega
    have two : u<ticks := Nat.lt_trans hi (by decide)
    simp only [Code.wave,select,band,accept,invert_bit _ _ hr one,invert_bit _ _ hr two,
      a,b,c,d,e,g,k,l,m,o,p]
  have z : bit q.wave r t=true := (q.first hr).2.2
  have w : u≤t := latest hi (same.symm.trans z)
  omega

end Rule30.Transit.Junction
