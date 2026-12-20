import Rule30.SelectorAtlas

/-!
The simultaneous output row also works on a ring. One period
contains exactly one complete array of backward light cones.
-/
namespace Rule30.Selector

variable {j k : Nat}

def circumference (k : Nat) := pitch k*2^(2^k)

theorem capacity (k : Nat) : 3≤circumference k := by
  have e : 0<(2:Nat)^(2^k) := Nat.pow_pos (by decide)
  have s : 3≤pitch k := by unfold pitch time;omega
  exact Nat.le_trans s (Nat.le_mul_of_pos_right _ e)

def ring (z : Address k) (i : Int) := strip (tables k) z (i%↑(circumference k))

theorem cyclic (z : Address k) (i : Int) : ring z (i+↑(circumference k))=ring z i := by
  simp [ring,Int.add_emod]

theorem segment (h : j<2^(2^k)) {i : Int}
    (l : site k j-↑(time k)≤i) (r : i≤site k j+↑(time k)) :
    0≤i ∧ i<↑(circumference k) := by
  have u := Nat.mul_le_mul_left (pitch k) h
  rw [Nat.mul_succ] at u
  have t : pitch k=2*time k+1 := rfl
  unfold site at l r
  unfold circumference
  omega

theorem circle (k : Nat) :
    (∀i, Pulse.Five.Simple (fun z : Address k => ring z i)) ∧
    (∀z : Address k, ∀i, ring z (i+↑(circumference k))=ring z i) ∧
    ∀f : Table k, ∃j<2^(2^k), ∀z, run (ring z) (time k) (site k j)=f z := by
  refine ⟨fun i => alphabet _ _,cyclic,?_⟩
  intro f
  obtain ⟨j,h,e⟩ := List.mem_iff_getElem.mp (includes f)
  have q : j<2^(2^k) := by rwa [population] at h
  refine ⟨j,q,fun z => Eq.trans (light_cone ?_) (on_strip _ z j f
    (List.getElem?_eq_some_iff.mpr ⟨h,e⟩))⟩
  intro i l r
  have a := segment q l r
  rw [ring,Int.emod_eq_of_lt a.1 a.2]

theorem resources (k : Nat) :
    time k=(396*k+660)*2^k+85 ∧
    boundary k=(588*k+972)*2^k+168 := by
  unfold time launch base charge pulses boundary wires lengthOf
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,←Nat.mul_assoc,show 12*33=396 by rfl]
  omega

end Rule30.Selector
