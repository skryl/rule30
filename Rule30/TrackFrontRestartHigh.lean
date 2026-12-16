import Rule30.TrackFrontRestartStep

namespace Rule30.TrackFront.Restart
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open QueueVeto.FuseTrack.Splice (pack left right)
open Coupler.Wicket (Ready Gate fire Low)
open Decision (Prefix)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 440000

/-! The high case 0111101 returns to 0101 immediately. Only
011111 can repeat in the absence of 0101. -/

private def belt (t : Nat) : Nat :=
  [0x400000000000000000000000,
   0x40000000000000000,
   0x80000000000000000000000000,
   0x100000000000000,
   0x20000000000000002000,
   0x100000001000000000000000100000,
   0x800000008000000080000000800000,
   0x20000000200000002000000020000,
   0x4000000040000000400000004000000,
   0x400000004000000040000000400,
   0x4000400040000000000040004000000,
   0x400000004000000040000000400].getD t 0

private theorem tableOK : ∀ t : Fin 11,
    Valid (2+39*↑t.val) false 7 (belt t.val) (belt (t.val+1)) := by decide +kernel

variable {x : Row} {a : Int} {t : Nat}

theorem follow (h : Gate x a) (z : word x a 7=94) (l : t≤11) :
    Band (run x t) a (2+39*↑t) 7 (belt t) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    refine ⟨h.1,?_⟩
    rw [z];decide
  | succ t ih =>
    have g := (ih (by omega)).next (tableOK ⟨t,by omega⟩)
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at g
    exact g

theorem fresh (h : Gate x a) (z : word x a 7=94) :
    word (run x 11) a 4=10 := by
  have f : ∀w : Fin 128,(belt 11).testBit w.val=true → w.val%2^4=10 := by decide +kernel
  rw [←Port.shrink _ _ 7 _ (by decide)]
  exact f ⟨word (run x 11) a 7,short ..⟩ (follow h z (by decide : 11≤11)).2

theorem casesHigh (h : Ready x a) (k : x (a+3)=true) :
    word x a 4=10 ∨ word x a 7=94 ∨ word x a 6=62 := by
  have v : ∀w : Fin 128,w.val%16=6 ∨ w.val%16=10 ∨ w.val%16=14 →
      w.val.testBit 3=true →
      ¬(w.val%16=14 ∧ (w.val.testBit 4=false ∨ (w.val.testBit 5=false ∧ w.val.testBit 6=false))) →
      w.val%16=10 ∨ w.val=94 ∨ w.val%64=62 := by decide +kernel
  have q := v ⟨word x a 7,short ..⟩
  dsimp only at q
  rw [show 16=2^4 by decide,show 64=2^6 by decide,
    Port.shrink _ _ _ _ (by decide),Port.shrink _ _ _ _ (by decide),
    Center.word_bit _ _ (show 3<7 by decide),Center.word_bit _ _ (show 4<7 by decide),
    Center.word_bit _ _ (show 5<7 by decide),Center.word_bit _ _ (show 6<7 by decide)] at q
  apply q h.1.2 k
  intro g
  have e := h.2.1.mp (.inr g)
  simp [k] at e

end Rule30.TrackFront.Restart
