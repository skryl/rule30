import Rule30.QueueVetoCalm
import Rule30.QueueVetoEarly
import Rule30.MovingLinkCourseClock

/-! A one-column reader and a separate diagnostic flip. The
arbitrary eastern continuation need not agree between the trials. -/
namespace Rule30.QueueVeto.Hops
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink.Course
variable {x : Row} {b : Int} {w n t : Nat}

set_option maxRecDepth 4096

theorem cancellation (h : Supply x b 151 (input true)) :
    run x 106 (b+89)=false ∧ Locked (veto (run x 106) (b+82)) (b+82) 11 := by
  obtain ⟨_,g,r⟩ := prepare h
  have a : Has (run x 106) (b+82+1) 11 0x716 := block r (by decide) (by decide +kernel)
  refine ⟨?_,?_,0x756,by decide,?_⟩
  · rw [show b+89=b+82+1+↑(6:Nat) by omega,←a 6 (by decide)]
    rfl
  · intro i
    rw [veto,if_neg (by omega),g]
  intro i l
  rw [veto]
  split
  · rw [show i=6 by omega]
    decide
  have e : ∀ i : Fin 11, i.val≠6 →
      (0x756:Nat).testBit i.val=(0x716:Nat).testBit i.val := by decide
  rw [←a _ l]
  exact e ⟨i,l⟩ (by dsimp;omega)

theorem report (h : Supply x b 151 (input true)) : Contact.Onset (Contact.alarm x b) 430 := by
  have f : First x b 429 := (minimum 151).mpr (by decide) x b h
  exact Contact.immediate h.1 f (by decide)

theorem noReport (h : Supply x b 117 (input false)) (i : Nat) : ¬Contact.alarm x b i := by
  have z : ∀ t, ¬hit (run x t) b := by simpa using (rest h).2.2 0
  exact Contact.safe (Contact.intact h.1 (fun t _ => z t))

theorem receiver {v : Bool} (h : Supply x b 151 (input v)) :
    (∃ i, Contact.alarm x b i) ↔ v=true := by
  cases v
  · have k : Supply x b 117 (input false) := ⟨h.1,fun i l => h.2 i (by omega)⟩
    exact ⟨fun ⟨i,r⟩ => False.elim (noReport k i r),by simp⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,(report h).1⟩⟩

end Rule30.QueueVeto.Hops
