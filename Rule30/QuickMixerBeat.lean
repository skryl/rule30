import Rule30.QuickMixerDelay

/-! A stationary column for the autonomous sample/emit loop.
The register changes one bit of the output word. The rest of the
column, including the entire sampler, is independent of the input. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000

def frontBits : Nat := 0x801e16
def rearBits : Nat := 0x20034006
def bits : Nat := 0xb0e9a6800d001a00785a0034006

def beat (t : Nat) := bits.testBit (t%108)

private def Uniform (b : Box) (a : Bool) :=
  ∀i : Fin b.size, (b.get i.val).testBit 0=a

set_option maxHeartbeats 6000000

private theorem fronts : ∀v,∀t : Fin 24,
    Uniform (front v t.val) (frontBits.testBit t.val) := by
  unfold Uniform
  decide +kernel

private theorem rears : ∀v,∀t : Fin 30,
    Uniform (rear v t.val) (rearBits.testBit t.val) := by
  unfold Uniform
  decide +kernel

private theorem read {x : Nat} {b : Box} {a : Bool}
    (h : InBox x b) (u : Uniform b a) : x.testBit 0=a := by
  obtain ⟨i,e⟩ := h
  rw [Agree.truncate _ 16 0 (by decide),show 2^16=65536 by decide,e]
  exact u i

variable {v : Bool} {x d : Nat}

theorem tail (a : InBox x (rear v 0)) (l : d<30) :
    (Decade.word x rest d).testBit 0=rearBits.testBit d := by
  apply read _ (rears v ⟨d,l⟩)
  induction d with
  | zero => exact a
  | succ d ih => exact (Sampler.rear_step (ih (by omega)) (by omega)).2

theorem sampling (a : Good v x) (l : d<54) :
    (Sampler.word x d).testBit 0=beat (30+d) := by
  by_cases h : d<24
  · have z : ∀i : Fin 24, frontBits.testBit i.val=beat (30+i.val) := by decide +kernel
    exact (read (Sampler.checked a d (by omega)).1
      (fronts v ⟨d,h⟩)).trans (z ⟨d,h⟩)
  obtain ⟨j,rfl⟩ : ∃j,d=24+j := ⟨d-24,by omega⟩
  have w := Sampler.merge (Sampler.checked a 24 (by decide)).1 (Sampler.output x)
  rw [show Lifetime.storeBit (Sampler.word x 24) (Sampler.output x)=Sampler.word x 24 by
    rw [Lifetime.storeBit,Sampler.output,if_pos rfl]] at w
  rw [split,tail w (by omega)]
  exact (show ∀i : Fin 30,rearBits.testBit i.val=beat (30+(24+i.val))
    by decide +kernel) ⟨j,by omega⟩

end Rule30.Quick.Seven.Mixer.Beat
