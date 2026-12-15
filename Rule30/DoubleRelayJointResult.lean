import Rule30.DoubleRelayJointEdit

/-!
A checkpoint offers three genuine one-site interventions on the same
autonomous trajectory. Flip the selector now or flip either signed
write as it is made. In each case all future source steps agree with
the corresponding alternative history.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Ruler

variable {x : Row} {q a b : Bool} {n m y : Nat}

theorem Code.consume (h : Code x q a b) :
    high (frame (lowEdit x) 2)=(high (frame x 4) ^^ q) := by
  let z : Row := fun j => (word q (!a) (!b)).testBit (j+2).toNat
  have g : Code z q (!a) (!b) := fun _ _ => rfl
  have t := Ruler.same (h.sameLow g) 2 (-2) (by decide)
  rw [←Ruler.add] at t
  change high (frame (lowEdit x) 2)=high (frame z 4) at t
  rw [t,h.writes.2.2,g.writes.2.2]
  cases a <;> cases b <;> cases q <;> rfl

theorem distinct (q : Bool) (y z t : Nat) (h : y≠z) :
    (source q y t).y≠(source q z t).y := by
  match t with
  | 0 => exact h
  | 1 =>
    change (Two.step program (state q y)).y ≠ (Two.step program (state q z)).y
    rw [test,test]
    exact h
  | t+2 =>
    rw [jump,jump]
    exact distinct _ _ _ t (by omega)

theorem Installed.feedback (h : Installed x q n y) (d : Bool) (t k : Nat)
    (ok : 512*n+3+2*whenAt (t+2)≤k) :
    let z := alternate q n y d
    full (frame (Machine.cut x d) (whenAt t)) k=source q z (t+2) ∧
    (full (frame (Machine.cut x d) (whenAt t)) k).y ≠
      (full (frame x (whenAt (t+2))) k).y := by
  have g : whenAt (t+2)=256+whenAt t := by unfold whenAt;omega
  have U := (h.cut d).observe k t (by omega)
  rw [←jump] at U
  rw [U,h.observe k _ ok]
  exact ⟨rfl,distinct _ _ _ _ (different q n y d)⟩

theorem causal (q : Bool) (y i t k : Nat)
    (ok : 4096*(y/4)+1024*i+3+2*whenAt (t+2)≤k) :
    let x := frame (line q y) (512*i)
    let n := 2*(4*(y/4)+i)
    full (frame x (whenAt (t+2))) k=source q (y+i) (t+2) ∧
    full (frame (Recurrent.toggle x 3) (whenAt (t+2))) k=source (!q) (y+i) (t+2) ∧
    high (frame (lowEdit x) 2)=(high (frame x 4) ^^ q) ∧
    opening (view (next x)) true=closing (view x) true ∧
    ∀ d, full (frame (cut x d) (whenAt t)) k=source q (alternate q n (y+i) d) (t+2) ∧
      (full (frame (cut x d) (whenAt t)) k).y≠(full (frame x (whenAt (t+2))) k).y := by
  have h := (prepared q y).cycle i
  obtain ⟨a,b⟩ := reroute q y i (t+2) k ok
  exact ⟨a,b,h.body.consume,h.body.cycle.2.2.2,fun d => h.feedback d t k (by omega)⟩

private theorem samples (n : Nat) :
    clock.clock.state n 0=bit n ∧ clock.clock.state n 1=bit (n/2) := by
  have f : clock.phase n=start false n := by
    rw [Rig.phase,start,instant,Bool.toNat_false,Nat.mul_zero,Nat.add_zero]
    rfl
  rw [clock.state,f]
  exact (code false n).bits.2

private theorem firstPair (c : Rig)
    (g : c.clock.state (2^0) 0=true) (h : c.clock.state (2^1) 1=true) :
    c.distance 0=1 ∧ c.distance 1=2 := by
  have t (i : Nat) (p : c.clock.state (2^i) i=true) : c.clock.tap i≤i := by
    apply Nat.le_of_not_gt
    intro neg
    have q : c.clock.state (2^i) i=false := c.clock.prior i i (by omega)
    rw [p] at q
    exact Bool.noConfusion q
  have u := t 0 g
  have v := t 1 h
  have w := c.clock.grows 0
  change c.clock.tap 0 < c.clock.tap 1 at w
  unfold Rig.distance;omega

/-- Two completely raw sites of the reloading bank are exactly the
first two dyadic taps of the all-precision canonical odometer. -/
theorem taps : clock.distance 0=1 ∧ clock.distance 1=2 := by
  have g : clock.clock.state (2^0) 0=true := by
    rw [(samples _).1]
    rfl
  have h : clock.clock.state (2^1) 1=true := by
    rw [(samples _).2]
    rfl
  exact firstPair clock g h

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
