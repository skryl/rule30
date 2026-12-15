import Rule30.ForwardLoomHistoryDigits

/-! Equality on a terminal band at arbitrary ordinary ticks
implies congruence of the two times, even off strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
open Ruler (frame)

variable (c : Clock) {u v k : Nat}

private theorem repeated {x : Row} {a : Int}
    (h : ∀ i≥a,frame x u i=frame x v i) (r : Nat) :
    ∀ i≥a,frame x (r*u) i=frame x (r*v) i := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro i hi
    rw [Nat.succ_mul,Nat.succ_mul,Ruler.add,Ruler.same ih _ _ hi,
        ←Ruler.add,Nat.add_comm (r*v),Nat.add_comm (r*v) v,Ruler.add,
        Ruler.same h _ _ hi,←Ruler.add]

private theorem apart (h : ∀ i≥c.tap k,frame c.x u i=frame c.x v i) (l : u≤v) :
    u%2^k=v%2^k := by
  have d : 2^k ∣ v-u := by
    apply (c.period u (v-u) k).mp
    rw [band,Nat.add_sub_of_le l]
    exact fun i hi _ => (repeated h c.P i (by omega)).symm
  obtain ⟨z,e⟩ := d
  rw [show v=u+2^k*z by omega,Nat.add_mul_mod_self_left]

theorem sameResidue (h : ∀ i≥c.tap k,frame c.x u i=frame c.x v i) :
    u%2^k=v%2^k := by
  rcases Nat.le_total u v with g|g
  · exact c.apart h g
  exact (c.apart (fun i hi => (h i hi).symm) g).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
