import Rule30.CompassPulseCarry

/-!
The handoff latency to a deeper carry can exceed one base
period. At every addressed ray the *next* read follows this
write, and would accept either value in its place.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse.Job
open Ruler (frame add)
open HeadContact (single Train)

variable (q : Job)

theorem timely_crossing (j : Nat) (h : q.Present j) :
    0<q.crossing j ∧ q.crossing j≤q.period*q.stride j := by
  have lo := q.tap_le j
  have s := q.span
  have u := (single.bounds (q.i+j)).2
  rw [Train.spacing,show single.period=1 from rfl,Nat.one_mul,Nat.pow_add] at u
  unfold crossing travel period stride
  cases z : zero q.a with
  | true =>
    simp only [if_true,P]
    unfold tap Train.ray w at *
    rw [show single.site=0 from rfl] at *
    omega
  | false =>
    simp only [Bool.false_eq_true,if_false,Nat.mul_one]
    have small : j<q.width := h.resolve_right (by simp [z])
    have bound := single.increasing (show q.i+j<q.i+q.width by omega)
    have budget := HeadBoundary.capacity (single.distance (q.i+q.width)+1)
    unfold tap Train.ray w Q at *
    rw [show single.site=0 from rfl] at *
    omega

theorem nearest (b n j m : Nat) (h : q.Present j) (v : q.value b n+1=2^j*m) :
    Path (q.gate b (n+q.stride j)) (q.tap j) q.w (zero q.a) ∧
      ∀ k, 0<k → k<q.stride j →
        ¬Path (q.gate b (n+k)) (q.tap j) q.w (zero q.a) := by
  cases z : zero q.a with
  | false =>
    rw [←z]
    refine ⟨(q.selected _ _ _ h).mpr ⟨m,?_⟩,?_⟩
    · rw [value,if_neg (by simp [z])] at v ⊢
      exact v
    rw [stride,if_neg (by simp [z])]
    intro k a b
    omega
  | true =>
    rw [←z]
    have dv : 2^j ∣ q.value b n+1 := ⟨m,v⟩
    have g (k : Nat) : q.value b (n+k)+1=q.value b n+1+k := by
      rw [value,if_pos z,value,if_pos z]
      omega
    rw [stride,if_pos z]
    constructor
    · rw [q.selected _ _ _ h,g]
      exact Nat.dvd_add dv (Nat.dvd_refl _)
    intro k l u p
    have d := (q.selected _ _ _ h).mp p
    rw [g] at d
    have e := Nat.le_of_dvd l ((Nat.dvd_add_iff_right dv).mpr d)
    omega

def remaining (j : Nat) := q.period*q.stride j-q.crossing j

theorem continuation (b n j : Nat) (h : q.Present j) :
    frame (q.hit b n j) (q.remaining j)=q.gate b (n+q.stride j) := by
  rw [hit,remaining,←add,Nat.add_sub_of_le (q.timely_crossing j h).2,
    gate,gate,stage,stage,Nat.mul_add,add _ (q.period*n),←add _ q.K,
    Nat.add_comm q.K,add _ (q.period*q.stride j)]

/-- A causal diagnostic at the receiving cell. The unmodified
orbit is the special case y = hit. -/
theorem handoff (b n j m : Nat) (h : q.Present j) (v : q.value b n+1=2^j*m)
    (y : Row) (same : ∀ k>q.tap j, y k=q.hit b n j k) :
    frame y (q.remaining j) (q.tap j)=y (q.tap j) ∧
      ∀ k>q.tap j, frame y (q.remaining j) k=q.gate b (n+q.stride j) k := by
  have f : frame (q.hit b n j) (q.remaining j) (q.tap j)=q.hit b n j (q.tap j) := by
    rw [q.continuation b n j h]
    exact (q.visit b n j m h v).2.2.1
  rw [←q.continuation b n j h]
  exact Path.reuse f same

/-- At arbitrarily late decisions, arbitrarily far writes under
the command pair on this same installed row. Both polarities of
the old digit occur. -/
theorem unbounded (b bound : Nat) (z : zero q.a=true) (v : Bool) :
    ∃ n j, bound<n ∧ bound<j ∧ bound<q.crossing j ∧
      Path (q.gate b n) (q.tap j) q.w true ∧ q.gate b n (q.tap j)=v ∧
      q.hit b n j (q.tap j)=(!v) := by
  let j := 2*(bound+q.L+1)
  let m := 2*(bound+b+1)+v.toNat
  have a : bound+b+1<m := by unfold m;omega
  have g : m≤2^j*m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  let n := 2^j*m-(b+1)
  have e : q.value b n+1=2^j*m := by rw [value,if_pos z];unfold n;omega
  obtain ⟨p,r⟩ := q.clear b n j m (.inr z) e
  have u : decide (m%2=1)=v := by
    unfold m
    cases v <;> simp <;> omega
  rw [u] at r
  rw [z] at p
  refine ⟨n,j,by unfold n;omega,by unfold j;omega,?_,p,r,?_⟩
  · have size := (single.bounds (q.i+j)).1
    unfold crossing travel tap Train.ray w
    rw [show single.site=0 from rfl]
    unfold j at *
    omega
  rw [hit,crossing,p.send,r]
  simp

end Rule30.Rotor.Front.Pair.Compass.Pulse.Job
