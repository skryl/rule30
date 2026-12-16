import Rule30.TrackFrontSignalResult
import Rule30.CouplerLeadRead

namespace Rule30.TrackFront.Signal
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Coupler.Wicket (Ready Low FirstLow before hold mask)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 700000

/-! Tick nine cannot uniformly be improved at this site, even
when the decision procedure has access to the whole prior trace. -/

def trial (b : Bool) : Row := fun i =>
  if i<0 then bit (2+i) else (if b then 0x25a else 0x24a : Nat).testBit i.toNat

theorem valid (b : Bool) : Ready (trial b) 0 ∧ trial b 3=true := by
  constructor
  · apply Coupler.Wicket.ready
    · intro i l
      rw [trial,if_pos l,Int.sub_zero]
    cases b <;> decide +kernel
  cases b <;> decide +kernel

theorem changed (i : Int) : trial true i≠trial false i ↔ i=4 := by
  by_cases h : i<0
  · simp [trial,h,show i≠4 by omega]
  rw [trial,trial,if_neg h,if_neg h]
  have c : (0x25a:Nat)=(0x24a:Nat) ^^^ 2^4 := by decide
  simp only [if_true,Bool.false_eq_true,if_false,c,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases y : i=4
  · subst i;decide
  simp [y,show 4≠i.toNat by omega]

theorem sameTrace : ∀t : Fin 9,pin (trial true) 0 t.val=pin (trial false) 0 t.val :=
  by decide +kernel

theorem split : FirstLow (trial true) 0 1 ∧ ¬Low (trial false) 0 1 := by
  have h (b : Bool) : Low (trial b) 0 1 ↔
      Coupler.Wicket.Lead.contacts (trial b) 0=true :=
    Coupler.Wicket.Lead.read (valid b).1 (valid b).2
  refine ⟨⟨(h true).mpr (by decide +kernel),?_⟩,fun u => ?_⟩
  · intro j l
    rw [show j=0 by omega]
    unfold Low;decide +kernel
  exact (show Coupler.Wicket.Lead.contacts (trial false) 0≠true by decide +kernel)
    ((h false).mp u)

theorem sharp (judge : (Fin 9 → Bool) → Prop)
    (sound : ∀x,Ready x 0 → x 3=true →
      (judge (fun t => pin x 0 t.val) ↔ Low x 0 1)) : False := by
  have d := (sound _ (valid true).1 (valid true).2).mpr split.1.1
  rw [show (fun t : Fin 9 => pin (trial true) 0 t.val)=
    (fun t : Fin 9 => pin (trial false) 0 t.val) from funext sameTrace] at d
  exact split.2 ((sound _ (valid false).1 (valid false).2).mp d)

end Rule30.TrackFront.Signal
