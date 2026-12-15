import Rule30.WatchHeadCanalTriple

/-! The three literal data cells are the highest changed rays for
addresses 1, 4, and 7. They occupy a single launch orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
open Watched.Control.Motion.Vault (Ray.walk)

set_option Elab.async false
set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem tested : ∀ a b c : Bool,
    Ray.walk (roof a b c>>>14) (32*2^1)=(roof a b c>>>14) ^^^ 1 ∧
    Ray.walk (roof a b c>>>5) (32*2^4)=(roof a b c>>>5) ^^^ 1 ∧
    Ray.walk (roof a b c) (32*2^7)=roof a b c ^^^ 1 := by decide +kernel

theorem focus (n : Nat) (a b c : Bool) :
    let e := sender n a b c
    e.tap 1=site n+62 ∧ e.tap 4=site n+53 ∧ e.tap 7=site n+48 := by
  intro e
  have h := installed n a b c
  rw [show site n+62=site n+48+↑(14:Nat) by omega,
    show site n+53=site n+48+↑(5:Nat) by omega]
  obtain ⟨f,g,j⟩ := tested a b c
  exact ⟨e.locate (h.higher 14) 1 f,e.locate (h.higher 5) 4 g,e.locate h 7 j⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 45000000 in
theorem launchOrbit : ∀ a b c : Bool, Ray.walk 0x39d728f69 (32*launch 0 (tape a b c))=
    roof a b c := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
