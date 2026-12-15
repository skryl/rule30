import Rule30.CompassBellApertureSevenSoundPortStrideAudit

/-! Propagation of a single change on the running loop. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride.Audit
open Packet

private def onestop0 : Stage := ⟨5,12,[2,4,12,20,26,30,34,36,44,46,50,52,58,60,62]⟩
private def onestop2 : Stage := ⟨5,16,[0,2,4,8,10,16,18,24,32,34,36,40,42,50,52,56,58]⟩
private def onestop5 : Stage := ⟨5,19,[0,7,11,14,19,22,24,27,31,32,35,39,43,46,48,51,54,55,56,59,62,63]⟩

private def onepath0 : List Stage :=
  [⟨5,23,[3,6,7,11,14,22,31,35,38,39,43,46,54,55,62]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem oneok0 : chain 6 onestop0 onepath0 onestop2=true := by decide +kernel

private def onepath2 : List Stage :=
  [⟨5,25,[1,6,10,13,15,23,25,26,29,30,33,38,42,45,47,49,54,57,58,61,62,63]⟩,
   ⟨5,14,[0,2,4,10,14,16,18,20,26,32,34,36,42,46,48,50,52,58]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem oneok2 : chain 8 onestop2 onepath2 onestop5=true := by decide +kernel

theorem editOne {x : Row} {b : Int} (h : Locked x b 6) :
    let y := Sentry.flip x (b+6)
    trace y b 6 5 ∧ First y b 5 ∧
    Has (run y 2) (b+1) 4 0 := by
  let y := Sentry.flip x (b+1+↑(5:Nat))
  have v : onestop0.holds y b := raised h (by decide) (by decide +kernel)
  have z : Lower y b 6 := lowerFlip h.1 _
  have s2 : trace y b 6 2 ∧ onestop2.holds (run y 2) b :=
    follows oneok0 z v
  obtain ⟨h2,v2⟩ := s2
  have s5 : trace (run y 2) b 8 3 ∧ onestop5.holds (run (run y 2) 3) b :=
    follows oneok2 h2.2 v2
  have h5 : trace y b 6 5 := thenTrace h2 s5.1
  have v5 := s5.2
  rw [←run_add] at v5
  rw [show b+6=b+1+↑(5:Nat) by omega]
  exact ⟨h5,lit h5 (low v5 (by decide) (by decide +kernel)) (by decide),
    low v2 (by decide) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride.Audit
