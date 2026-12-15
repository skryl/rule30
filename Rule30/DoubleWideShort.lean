import Rule30.DoubleWide
import Rule30.DoubleWideShortLead

/-!
The thirty-ray implementation admits a six-read decoder on the
same signed orbit and for ordinary runs. Its first three observations
choose the remaining three. It works at every tick, without a phase
test or access to the mask or counter values.
-/
namespace Rule30.Double.Wide
open Mask (Table atTime first last value tags span)
open Stored (distance)
variable (m : Table) (s : State)

theorem short_past (d : Nat) :
    short (fun i => world ((compiler m).terminal m s) (-↑d-↑i) 0)=
      value m s (64*last m s-↑d) := by
  rw [Mask.value_back]
  by_cases a : d<distance m s
  · apply short_middle _ _ a
    intro i h
    rw [show -(d:Int)-↑i= -↑(d+i:Nat) by omega,sample m s h]
  have e : scheduled (span m s) (tags m s) d=0 := by
    unfold distance at a
    rw [scheduled,if_neg (by omega)]
  rw [e]
  by_cases b : d<(compiler m).gap m s
  · let k := d-distance m s
    have g : (compiler m).gap m s=distance m s+142 := rfl
    apply short_prefix m (d:=k) (by unfold k;omega)
    intro i hi
    rw [show -(d:Int)-↑i= -↑(distance m s+(k+i):Nat) by unfold k;omega,prefix_sample m s hi]
  let X := fun j : Nat => world ((compiler m).terminal m s) (-↑((compiler m).gap m s+j:Nat)) 0
  have h := short_before m (atTime m s ((compiler m).origin m s)) X
    (early_sample m s) (d-(compiler m).gap m s)
  rw [← h]
  apply short_eq
  intro i _
  unfold X
  rw [show -(d:Int)-↑i= -↑((compiler m).gap m s+(d-(compiler m).gap m s+i):Nat) by omega]

theorem short_temporal (z : Int) :
    short (fun i => world ((compiler m).terminal m s) (z-64*last m s-↑i) 0)=value m s z := by
  by_cases h : z≤64*last m s
  · have a := short_past m s (64*last m s-z).toNat
    rwa [show -↑(64*last m s-z).toNat=z-64*last m s by omega,
      show 64*last m s-↑(64*last m s-z).toNat=z by omega] at a
  have v : value m s z=0 := by
    by_cases g : value m s z=0
    · exact g
    have := Mask.value_bounds g
    omega
  have a := (compiler m).terminal_marked m s
  have b := (alarm_word (seed.shift ((compiler m).terminal m s) 0)).mp a
  rw [Nat.shiftRight_zero] at b
  have nz : (tags m s 0).val≠0 := by
    simp only [tags,Int.natCast_zero,Int.sub_zero]
    exact Mask.last_active m s
  rw [v]
  exact short_after _ _ _ (fun y => world ((compiler m).terminal m s) y 0) b nz
    (fun _ l => sample m s (by unfold distance;omega))
    (fun j => congrFun (world.pos _ j) 0) _ (by omega)

/-- Read at ticks t, t+1, t+2, then either t+3 and t+4 or t+4 and
t+5, finally t+8. -/
def receive (x : Row) (t : Nat) := short (fun i => run x (t+(8-i)) 0)

theorem short_all (t : Nat) : receive (warm m s) t=value m s (↑t-56) := by
  rw [← short_temporal,receive]
  apply short_eq
  intro i h
  rw [warm_at,show (↑(t+(8-i):Nat):Int)-64-64*last m s=
    ↑t-56-64*last m s-↑i by omega]

theorem short_receives (t : Nat) :
    receive (warm m s) t=3 ↔
      ∃ n : Nat, t=56+64*n ∧ done (iterateSource (Mask.step m) s n) := by
  rw [short_all,Mask.value]
  constructor
  · intro h
    split at h
    · refine ⟨(t-56)/64,by omega,?_⟩
      rw [show ((t:Int)-56)/64=↑((t-56)/64:Nat) by omega,Mask.atTime_nat,State.tag_three] at h
      exact h
    contradiction
  rintro ⟨n,rfl,h⟩
  rw [if_pos (by omega),show ((↑(56+64*n:Nat):Int)-56)/64=↑n by omega,Mask.atTime_nat,
    State.tag_three]
  exact h

theorem short_halt :
    Halts (Mask.step m) done s ↔ ∃ t, receive (warm m s) t=3 := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(short_receives _ _ _).mpr ⟨n,rfl,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨n,_,g⟩ := (short_receives _ _ _).mp h
  exact ⟨n,g⟩

end Rule30.Double.Wide
