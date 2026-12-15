import Rule30.DoubleTapeProbeTwinClip

/-! Canonical orbit ages admit arbitrary finite reads, but cannot
recognize western zero by an eventual finite-window hit. Every
finite observation recurs at unboundedly large western inputs.
This statement concerns startPair, without a prepared gap. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

theorem startPair.period (a n k d : Nat) (j : Int) (hi : tap k<j) :
    startPair (a+radix k*d) n j=startPair a n j := by
  rw [startPair,startPair,load,load]
  split
  · have q := rays.right k (duration (Seven.phase (6*a))) (48*d) hi
    rw [←radix.ticks] at q
    rw [age,age]
    rw [show duration (Seven.phase (6*(a+radix k*d)))=
        duration (Seven.phase (6*a))+duration (radix k)*(48*d) by
      unfold duration Seven.phase
      rw [Nat.mul_assoc 64640 (radix k) (48*d),Nat.mul_left_comm (radix k) 48 d]
      omega]
    exact q
  rfl

theorem startPair.cone (a n through bound : Nat) (cut : Int) :
    ∃ b>bound, ∀ t≤through, ∀ j≥cut,
      run (startPair b n) t j=run (startPair a n) t j := by
  let k := (tap 0+↑through-cut).toNat+1
  have g := rays.upper k
  have q : tap k<cut-↑through := by unfold k at *;omega
  refine ⟨a+radix k*(bound+1),?_,?_⟩
  · have l := Nat.mul_le_mul_right (bound+1) (radix.min k)
    omega
  intro t le j lo
  apply light_cone
  intro i hi _
  exact startPair.period _ _ k _ _ (by omega)

theorem startPair.hit (d : Detector) (a n bound : Nat)
    (h : d.eventually (startPair a n)) :
    ∃ b>bound, d.eventually (startPair b n) := by
  obtain ⟨t,p⟩ := h
  obtain ⟨b,lt,e⟩ := startPair.cone a n t bound d.start
  exact ⟨b,lt,t,fun j => (e t (Nat.le_refl _) _ (by omega)).trans (p j)⟩

theorem startPair.noZero (d : Detector) (n : Nat) :
    ¬(∀ a, d.eventually (startPair a n) ↔ a=0) := by
  intro h
  obtain ⟨b,lt,p⟩ := startPair.hit d 0 n 0 ((h 0).mpr rfl)
  have := (h b).mp p
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
