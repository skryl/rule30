import Rule30.CouplerWindowMarker
import Rule30.CouplerWakeVeto

/-! The fourth-site test needs the eighth guard cell for this header.
The third-site test with the intrinsic phase mark still works. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry QueueVeto.Contact Repetition
namespace Window

def shorter := lay 0 11 0xe496

theorem seven : Lower shorter 0 11 ∧ Has shorter (0+1) 7 0x16 := by
  refine ⟨lower 0 11 0xe496,?_⟩
  intro i hi
  rw [shorter,upper]
  have e : ∀ j : Fin 7, (0x16:Nat).testBit j.val=(0xe496:Nat).testBit j.val :=
    by decide +kernel
  exact e ⟨i,hi⟩

theorem false_low : Wake.Low shorter 0 17 := by
  have e : inspect (fun _ z => !z.testBit 3) 17 11 0xe496=true := by decide +kernel
  obtain ⟨_,y,a,r⟩ := inspected e 0
  refine ⟨by decide,?_⟩
  rw [shorter,r,show (0:Int)+4=0+1+↑(3:Nat) by omega,upper]
  rw [Bool.not_eq_true'] at a
  exact a

theorem quiet : Off shorter 0 := by
  have k : inspect sleeps 28 11 0xe496=true := by decide +kernel
  exact silent k 0

theorem sharp : (∃ t, Wake.Low shorter 0 t) ∧
    ¬Failed (run shorter) 0 ∧ ¬∃ t, marker shorter 0 t := by
  have q := repeats seven.1 quiet 0
  simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at q
  obtain ⟨h,g⟩ := load seven.1 (seven.2.replace (by decide) (by decide +kernel))
  refine ⟨⟨17,false_low⟩,q,?_⟩
  rw [h.correct g]
  rintro ⟨t,u⟩
  exact quiet 0 t (by simpa using u)

theorem both (v : Bool) : Onset (marker (Wake.initial v) 0) 37 := by
  have a := Wake.prepared v
  obtain ⟨h,g⟩ := load a.1 (a.2.replace (by decide) (by decide +kernel))
  exact (h.onset g 37).mpr (Wake.arrival39 v)

end Window
end Rule30.Coupler
