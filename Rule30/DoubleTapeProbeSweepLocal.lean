import Rule30.DoubleTapeProbeSweepProbe

/-! The low digit can also be tested using only one cell at each
date. The head begins on ray −3 and goes through −4 and −6 before
the serial comparisons from −7 west. Every sample is a single
actual Rule 30 bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def mouth (z : Memory) (w : Nat) :=
  z.cells (-3) && (advance z (radix w)).cells (-4) &&
    (advance z (radix w*3)).cells (-6)

def point (z : Memory) : Nat → Bool
  | 0 => mouth z 0
  | k+1 => mouth z (k+1) &&
    (scan (advance z (radix (k+1)*3)) (k+1) k (256*radix (k+1))).getD false

variable {z : Memory} {w : Nat}

theorem mouth.correct (h : Valid z) (w : Nat) : mouth z w=(low z == 0) := by
  have u : tap z w< -6 := by unfold tap ray;omega
  have l := right h w 1 (-4) (by omega)
  rw [Nat.mul_one] at l
  obtain ⟨d,a⟩ := h.ready
  have eq : ∀ (b : Bool) (x : Digit),
      ((input fast b x).testBit 3 && (input fast b x).testBit 2 &&
       (input fast b x).testBit 0)=(x.val==0) := by decide +kernel
  rw [mouth,l,right h w 3 _ u,show low z=d.val from a.measure.1,←eq (pin z)]
  rw [show z.cells (-3)=_ from a 3,show z.cells (-4)=_ from a 2,show z.cells (-6)=_ from a 0]

theorem unchanged (h : Valid z) (w n : Nat) :
    test (advance z (radix w*n)) w=test z w := by
  apply Bool.eq_iff_iff.mpr
  rw [(h.after _).immediate,h.repeat,h.immediate]

theorem point.correct (a : Origin z) (w : Nat) : point z w=test z w := by
  cases w with
  | zero => exact mouth.correct a.valid _
  | succ k =>
    let v := advance z (radix (k+1)*3)
    have r := probe.correct (a.after (radix (k+1)*3)) (Nat.le_refl (k+1))
    have p : mouth z (k+1)=mouth v (k+1) := by
      unfold mouth
      have h := a.valid
      have u : tap z (k+1)< -6 := by unfold tap ray;omega
      unfold v
      rw [right h _ _ _ (by omega : tap z (k+1)< -3),←advance.add,←advance.add]
      rw [show radix (k+1)*3+radix (k+1)=radix (k+1)*4 by omega,
        show radix (k+1)*3+radix (k+1)*3=radix (k+1)*6 by omega]
      have l := right h (k+1) 1 (-4) (by omega)
      rw [Nat.mul_one] at l
      rw [l,right h (k+1) 3 _ u,right h (k+1) 4 _ (by omega),right h (k+1) 6 _ u]
    rw [point,p,mouth.correct (a.after _).valid]
    exact r.trans (unchanged a.valid _ _)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
