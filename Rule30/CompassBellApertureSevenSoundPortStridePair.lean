import Rule30.CompassBellApertureSevenSoundPortStrideAudit

/-! Propagation of a single change on the running loop. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride.Audit
open Packet

private def stop0 : Stage := ⟨5,8,[3,5,13,21,31,35,37,45,47,51,53,61,63]⟩
private def stop11 : Stage := ⟨5,6,[0,2,8,14,16,26,32,34,40,46,48,50,56]⟩
private def stop13 : Stage := ⟨4,10,[1,2,13,18,25,33,34,42,45,49,50,58]⟩
private def stop16 : Stage := ⟨4,11,[0,2,6,10,16,18,26,30,34,38,42,48,54,58,62]⟩

private def path0 : List Stage :=
  [⟨5,13,[1,5,13,21,29,33,37,45,53,61]⟩,
   ⟨5,4,[3,5,13,21,35,37,45,51,53,61]⟩,
   ⟨5,30,[5,13,21,29,37,45,53,61]⟩,
   ⟨5,3,[4,12,20,36,44,52,60]⟩,
   ⟨5,4,[6,14,22,38,46,54,62]⟩,
   ⟨5,14,[3,11,19,35,43,51,59]⟩,
   ⟨5,2,[5,9,25,29,37,41,53,57,61]⟩,
   ⟨5,22,[5,13,15,21,31,37,45,47,61,63]⟩,
   ⟨5,19,[0,4,12,16,20,32,36,44,48,52,60]⟩,
   ⟨5,28,[1,7,15,23,25,33,39,47,49,55,57,63]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem ok0 : chain 8 stop0 path0 stop11=true := by decide +kernel

private def path11 : List Stage :=
  [⟨5,10,[0,7,11,12,19,24,28,31,32,35,39,43,44,48,51,55,56,60]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem ok11 : chain 19 stop11 path11 stop13=true := by decide +kernel

private def path13 : List Stage :=
  [⟨4,10,[2,6,10,14,20,26,30,34,36,38,42,46,50,52,54,62]⟩,
   ⟨4,10,[2,6,10,18,23,26,30,34,38,42,50,54,55,58,63]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem ok13 : chain 21 stop13 path13 stop16=true := by decide +kernel

theorem editPair {x : Row} {b : Int} (h : Locked x b 8) :
    let y := Sentry.flip x (b+5)
    trace y b 8 16 ∧ First y b 16 ∧
    Has (run y 11) (b+1) 6 6 ∧ Has (run y 13) (b+1) 4 10 := by
  let y := Sentry.flip x (b+1+↑(4:Nat))
  have v : stop0.holds y b := raised h (by decide) (by decide +kernel)
  have z : Lower y b 8 := lowerFlip h.1 _
  have s11 : trace y b 8 11 ∧ stop11.holds (run y 11) b :=
    follows ok0 z v
  obtain ⟨h11,v11⟩ := s11
  have s13 : trace (run y 11) b 19 2 ∧ stop13.holds (run (run y 11) 2) b :=
    follows ok11 h11.2 v11
  have h13 : trace y b 8 13 := thenTrace h11 s13.1
  have v13 := s13.2
  rw [←run_add] at v13
  have s16 : trace (run y 13) b 21 3 ∧ stop16.holds (run (run y 13) 3) b :=
    follows ok13 h13.2 v13
  have h16 : trace y b 8 16 := thenTrace h13 s16.1
  have v16 := s16.2
  rw [←run_add] at v16
  rw [show b+5=b+1+↑(4:Nat) by omega]
  exact ⟨h16,lit h16 (low v16 (by decide) (by decide +kernel)) (by decide),
    low v11 (by decide) (by decide +kernel),low v13 (by decide) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride.Audit
