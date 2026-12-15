import Rule30.DoubleRelayBalanceClock

/-!
The simultaneous register contains Y-X at every precision. For
nonzero Y-X its first discrepancy from the origin is the tap indexed
by the exponent of two in the difference, in either order.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Arithmetic

def difference (x y : Nat) := x-y+(y-x)

theorem before (n i : Nat) :
    ∀ j>atRay i, load (n+2^i) j=load n j := by
  intro j hj
  by_cases p : 0≤j
  · rw [loaded _ _ p,loaded _ _ p]
  have h := clock.same (delay:=id) (fun _ _ _ _ => rfl) n i (-1-j).toNat
    (by unfold atRay loc at hj;omega)
  change iterate retreat (n+2^i) Odometer.blank _=iterate retreat n Odometer.blank _ at h
  rw [state,state,bits,bits,show loc (-1-j).toNat=j by unfold loc;omega] at h
  simpa using h

theorem changed (n i : Nat) :
    Rightmost (load (n+2^i)) (load n) (atRay i) := by
  refine ⟨?_,before n i⟩
  have h := clock.flip (delay:=id) (fun _ _ _ _ => rfl) n i
  change iterate retreat (n+2^i) Odometer.blank (clock.tap i)=
    (!iterate retreat n Odometer.blank (clock.tap i)) at h
  rw [state,state,bits,bits] at h
  intro e
  unfold atRay at e
  rw [e] at h
  exact (show ∀ b : Bool, b≠(!b) by decide) _ h

theorem prior (n i k : Nat) :
    ∀ j>atRay i, load (n+2^i*k) j=load n j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro j hj
    rw [Nat.mul_succ,←Nat.add_assoc,before _ _ j hj,ih _ hj]

theorem nearest (n i k : Nat) :
    Rightmost (load (n+2^i*(2*k+1))) (load n) (atRay i) := by
  refine ⟨?_,prior _ _ _⟩
  have g : atRay (i+1)<atRay i := by
    have := clock.grows i
    unfold atRay loc;omega
  rw [show n+2^i*(2*k+1)=n+2^i+2^(i+1)*k by
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_add,Nat.mul_one];omega,
    prior _ _ _ _ g]
  exact (changed n i).1

theorem active {x y i k : Nat} (h : difference x y=2^i*(2*k+1)) :
    Rightmost (remain x y) basis (atRay i) := by
  have e : Rightmost (load y) (load x) (atRay i) := by
    unfold difference at h
    by_cases p : x≤y
    · rw [show y=x+2^i*(2*k+1) by omega]
      exact nearest _ _ _
    rw [show x=y+2^i*(2*k+1) by omega]
    have t := nearest y i k
    exact ⟨Ne.symm t.1,fun _ u => (t.2 _ u).symm⟩
  have q : Rightmost (remain x y) (remain x x) (atRay i) := Ruler.front e _
  rwa [origin] at q

theorem decode (x y w : Nat) :
    (clock.decode id (bits (remain x y)) w+x)%2^w=y%2^w := by
  let k := y+2^w*x
  have p : x≤k := by
    have : x≤2^w*x := Nat.le_mul_of_pos_left x (Nat.two_pow_pos w)
    unfold k;omega
  have f : ∀ j≥atRay w+1, load k j=load y j := fun j hj => prior _ _ _ _ (by omega)
  have h : clock.decode id (bits (remain x y)) w=(k-x)%2^w := by
    apply clock.read (delay:=id) (fun _ _ _ _ => rfl)
    intro i hi
    change bits (remain x y) (clock.tap i)=iterate retreat (k-x) Odometer.blank (clock.tap i)
    rw [state,←remainOld k x p,bits,bits]
    have g : atRay w+1≤loc (clock.tap i) := by
      have := clock.increasing hi
      unfold atRay loc;omega
    rw [remain,remain,Ruler.same f _ _ g]
  rw [h,Nat.mod_add_mod,Nat.sub_add_cancel p]
  simp [k]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
