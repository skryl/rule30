import Rule30.DoubleShortCheck
import Rule30.DoubleTemporal

/-!
Joint zero is equivalent both to one literal eight-tick word and to a
six-tap predicate inside the same window. This holds on every signed
orbit of the stored compiler and for ordinary forward sampling from
the first tick of a warm launch.
-/
namespace Rule30.Double.Stored
open Mask
variable (m : Table) (s : State)

private theorem six_past (d : Nat)
    (p : Pulse.six (fun i => world ((stored m).terminal m s) (-↑d-↑i) 0)=true) :
    value m s (64*last m s-↑d)=3 := by
  rw [value_back]
  by_cases a : d<distance m s
  · refine Pulse.six_middle _ _ a ?_ p
    intro i h
    rw [show -(d:Int)-↑i= -↑(d+i:Nat) by omega,sample m s h]
  by_cases b : d<(stored m).gap m s
  · let k := d-distance m s
    have g : (stored m).gap m s=distance m s+128 := rfl
    have l : k<128 := by unfold k;omega
    have ok (i : Nat) (hi : k+i<128) :
        world ((stored m).terminal m s) (-↑d-↑i) 0=Pulse.bits m (k+i) := by
      rw [show -(d:Int)-↑i= -↑(distance m s+(k+i):Nat) by unfold k;omega,prefix_sample m s hi]
    rw [Pulse.six_prefix m l ok] at p
    contradiction
  let X := fun j : Nat => world ((stored m).terminal m s) (-↑((stored m).gap m s+j:Nat)) 0
  have h := Pulse.six_before (represent m (atTime m s ((stored m).origin m s))) X
    (by intro j; rw [same];exact early_sample ..) (d-(stored m).gap m s)
  have e (i : Nat) (_ : i<8) :
      world ((stored m).terminal m s) (-↑d-↑i) 0=X (d-(stored m).gap m s+i) := by
    unfold X
    rw [show -(d:Int)-↑i= -↑((stored m).gap m s+(d-(stored m).gap m s+i):Nat) by omega]
  rw [Pulse.six_eq e,h] at p
  contradiction

theorem short_six (z : Int) :
    Pulse.six (fun i => world ((stored m).terminal m s) (z-64*last m s-↑i) 0)=true ↔
      value m s z=3 := by
  constructor
  · intro p
    by_cases h : z≤64*last m s
    · have a := six_past m s (64*last m s-z).toNat
      rw [show -↑(64*last m s-z).toNat=z-64*last m s by omega,
        show 64*last m s-↑(64*last m s-z).toNat=z by omega] at a
      exact a p
    have a := (stored m).terminal_marked m s
    have b := (alarm_word (seed.shift ((stored m).terminal m s) 0)).mp a
    rw [Nat.shiftRight_zero] at b
    have nz : (tags m s 0).val≠0 := by
      simp only [tags,Int.natCast_zero,Int.sub_zero]
      exact last_active m s
    have e := Pulse.six_after _ _ _ (fun y => world ((stored m).terminal m s) y 0) b nz
      (fun _ l => sample m s (by unfold distance;omega))
      (fun j => congrFun (world.pos _ j) 0) (z-64*last m s) (by omega)
    rw [e] at p
    contradiction
  rw [← temporal]
  exact fun h => Pulse.joint_six (Pulse.decoded_joint h)

/-- The eight-bit word can be checked without knowing any clock phase,
table bits, supports or counter values. -/
theorem short (z : Int) :
    Pulse.joint (fun i => world ((stored m).terminal m s) (z-64*last m s-↑i) 0)=true ↔
      value m s z=3 := by
  constructor
  · exact fun h => (short_six _ _ _).mp (Pulse.joint_six h)
  rw [← temporal]
  exact Pulse.decoded_joint

/-- Begin checking at tick t. The current tick is t+7. -/
def jointAt (x : Row) (t : Nat) := Pulse.joint (fun i => run x (t+(7-i)) 0)
def sixAt (x : Row) (t : Nat) := Pulse.six (fun i => run x (t+(7-i)) 0)

private theorem joint_value (t : Nat) :
    value m s (↑t-57)=3 ↔
      ∃ n : Nat, t=57+64*n ∧ done (iterateSource (Mask.step m) s n) := by
  rw [value]
  constructor
  · intro h
    split at h
    · refine ⟨(t-57)/64,by omega,?_⟩
      rw [show ((t:Int)-57)/64=↑((t-57)/64:Nat) by omega,atTime_nat,State.tag_three] at h
      exact h
    contradiction
  rintro ⟨n,rfl,h⟩
  rw [if_pos (by omega),show ((↑(57+64*n:Nat):Int)-57)/64=↑n by omega,atTime_nat,
    State.tag_three]
  exact h

private theorem tap (t i : Nat) (hi : i<8) :
    run (warm m s) (t+(7-i)) 0=
      world ((stored m).terminal m s) (↑t-57-64*last m s-↑i) 0 := by
  rw [warm_at,show (↑(t+(7-i):Nat):Int)-64-64*last m s=
    ↑t-57-64*last m s-↑i by omega]

theorem jointAt_iff (t : Nat) :
    jointAt (warm m s) t=true ↔
      ∃ n : Nat, t=57+64*n ∧ done (iterateSource (Mask.step m) s n) := by
  rw [← joint_value,← short,jointAt]
  simp only [Pulse.joint,tap m s t _ (Fin.isLt _)]

theorem sixAt_iff (t : Nat) :
    sixAt (warm m s) t=true ↔
      ∃ n : Nat, t=57+64*n ∧ done (iterateSource (Mask.step m) s n) := by
  rw [← joint_value,← short_six,sixAt,Pulse.six_eq (tap m s t)]

theorem short_halt :
    Halts (Mask.step m) done s ↔ ∃ t, jointAt (warm m s) t=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(jointAt_iff _ _ _).mpr ⟨n,rfl,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨n,_,g⟩ := (jointAt_iff _ _ _).mp h
  exact ⟨n,g⟩

end Rule30.Double.Stored
