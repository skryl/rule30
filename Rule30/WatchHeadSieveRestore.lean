import Rule30.WatchHeadSieveTrial

/-! A trip with suffix 10001 at sites 27 through 31 creates two raw
contacts. Neither qualifies, and the same receiver returns. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (clock build)

def rebuild (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => Watched.tick (clock (16+n)) (rebuild x n)

private def testFour (x : Nat) :=
    (∀ j : Fin 4, let y := rebuild x j.val
                  (clock (16+j.val)=false → y.testBit 0=false) ∧
                  detected y=decide (j.val=0 ∨ j.val=2) ∧ y/64%2^27≠0x12ae8f) ∧
    field 20 (rebuild x 4)

private theorem checkFour : ∀ b : Fin 32, testFour (0x44aba3fa+2^31*b.val) := by
  unfold testFour;decide +kernel

private theorem similar {x y n : Nat} (h : Watched.Match x y 36) (l : n≤4) :
    Watched.Match (rebuild x n) (rebuild y n) (36-n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [rebuild,rebuild]
    apply Watched.Match.tick
    rw [show 36-(n+1)+1=36-n by omega]
    exact ih (by omega)

private theorem checkFull {x : Nat} (a : x%2^31=0x44aba3fa) : testFour x := by
  obtain ⟨p,g⟩ := checkFour ⟨x/2^31%32,by omega⟩
  dsimp only at p g
  rw [show 0x44aba3fa+2^31*(x/2^31%32)=x%2^36 by omega] at p g
  refine ⟨?_,(consistent (t:=20) ((similar (Watched.initial x 36) (n:=4) (by decide)).restrict (by decide))).2.mpr g⟩
  intro j
  have m := similar (Watched.initial x 36) (n:=j.val) (by omega)
  obtain ⟨b,c,d⟩ := p j
  dsimp only at b c d ⊢
  refine ⟨fun h => (m 0 (by omega)).trans (b h),?_,?_⟩
  · exact (consistent (t:=0) (m.restrict (by omega))).1.trans c
  have r := (m.restrict (m:=33) (by omega)).clip
  omega

def restoredWord (z : Nat) := rebuild (whole z 16) 4 >>> 26

theorem restore {z : Nat} (a : allowed z) (b : gate z=true) (c : upper z 16%32=17) :
    allowed (restoredWord z) ∧ run (station z) 20=station (restoredWord z) ∧
    (∀ t<20, ¬guarded.fires (run (station z) t)) ∧
    ∀ t<20, raw.fires (run (station z) t) ↔ t=16 ∨ t=18 := by
  obtain ⟨e,g,k⟩ := result a b
  rw [←g,Nat.shiftRight_eq_div_pow] at c
  obtain ⟨p,q⟩ := checkFull (x:=whole z 16) (by omega)
  have atTick (j : Nat) (l : j≤4) :
      run (station z) (16+j)=build (Watched.Control.ground (16+j)) (rebuild (whole z 16) j) := by
    induction j with
    | zero => exact e
    | succ j ih =>
      rw [←Nat.add_assoc,run,ih (by omega),Sentry.step _ _ (p ⟨j,by omega⟩).1,rebuild]
  obtain ⟨v,w⟩ := leaves q
  refine ⟨v,?_,?_,?_⟩
  · rw [show 20=16+4 by decide,atTick _ (by decide),
      show Watched.Control.ground (16+4)=Watched.Control.ground 0 from
        (Watched.Control.period 10).trans (Watched.Control.period 0)]
    exact congrArg (build (Watched.Control.ground 0)) w
  · intro t l
    by_cases h : t<16
    · exact fun f => (hit a b).2 t h (refines f)
    rw [show t=16+(t-16) by omega,atTick _ (by omega),compare]
    exact (p ⟨_,by omega⟩).2.2
  intro t l
  by_cases h : t<16
  · exact iff_of_false ((hit a b).2 t h) (by omega)
  have d := (p ⟨t-16,by omega⟩).2.1
  dsimp only at d
  rw [show t=16+(t-16) by omega,atTick _ (by omega),reading,d,decide_eq_true_eq]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
