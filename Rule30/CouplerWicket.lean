import Rule30.TrackFrontAlarm
import Rule30.CompassQueueFlarePortReady

/-! A stationary four-bit gate inside the waiting Flare front. -/
namespace Rule30.Coupler.Wicket
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false

def Gate (x : Row) (a : Int) :=
  Base x a 2 ∧ (word x a 4=6 ∨ word x a 4=10 ∨ word x a 4=14)

def fire (x : Row) (a : Int) :=
  (word x a 4=6 ∧ x (a+4)=true) ∨
  (word x a 4=14 ∧ (x (a+4)=false ∨ (x (a+5)=false ∧ x (a+6)=false)))

def mask : Nat → Nat
  | 0 => 0x4400044044000440440004400400044044000440440004404400044004000440
  | 1 => 0x400040004000404040004000400040404000400000004040400040004000404
  | 2 => 0x800088008000880000008000800088008000880000008000000080008000880
  | 3 => 0x100010001000100010001000100010001000100000001000100010001000100
  | 4 => 0x2000200020002000000020002000200020002000000020000000200020002000
  | 5 => 0x10001000100000000000100010001000100010000000100000001000100010
  | 6 => 0x8080800000008000808000000080800080008000008000008080000000808000
  | 7 => 0x2000000020002000200020002000200020000000200020002000200020002
  | 8 => 0x404000404000004040400000400000400040004040000000400000004000004
  | 9 => 0x40000000440004004004000044000000040000004000040040040000440
  | 10 => 0x400040404040400040004040404040004000400000400000400040404000400
  | 11 => 0x4040040044000400004004000400040004400400400004000040040004000400
  | _ => 0

set_option maxHeartbeats 8000000 in
private theorem table : ∀t : Fin 11,
    Valid (2+39*↑t.val) false 8 (mask t.val) (mask (t.val+1)) := by decide +kernel

variable {x : Row} {a : Int} {t : Nat}

theorem spot (h : Gate x a) : Spot x (2-a) a := by
  rw [Spot,Int.sub_add_cancel]
  refine ⟨h.1,?_⟩
  have q := word_bit x a (show 0<4 by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  rw [←q]
  rcases h.2 with e|e|e <;> rw [e] <;> decide

theorem start (h : Gate x a) : (mask 0).testBit (word x a 8)=true ↔ ¬fire x a := by
  have g : ∀w : Fin 256,w.val%16=6 ∨ w.val%16=10 ∨ w.val%16=14 →
      ((mask 0).testBit w.val=true ↔
        ¬((w.val%16=6 ∧ w.val.testBit 4=true) ∨
          (w.val%16=14 ∧ (w.val.testBit 4=false ∨ (w.val.testBit 5=false ∧ w.val.testBit 6=false))))) := by decide +kernel
  have e : word x a 8%16=word x a 4 := Port.shrink x a 8 4 (by decide)
  have y := g ⟨word x a 8,short ..⟩ (by dsimp only;rw [e];exact h.2)
  dsimp only at y
  rw [e,word_bit _ _ (show 4<8 by decide),word_bit _ _ (show 5<8 by decide),word_bit _ _ (show 6<8 by decide)] at y
  exact y

theorem hold (h : Gate x a) (l : ¬fire x a) (b : t≤11) :
    Band (run x t) a (2+39*↑t) 8 (mask t) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact ⟨h.1,(start h).mpr l⟩
  | succ t ih =>
    have g := (ih (by omega)).next (table ⟨t,by omega⟩)
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at g
    exact g

theorem cycle (h : Gate x a) (l : ¬fire x a) : Gate (run x 11) a ∧
    (fire (run x 11) a ↔ run x 11 (a+3)=false) ∧
    (fire (run x 11) a → word (run x 11) a 6=54) := by
  have g := hold h l (t:=11) (by decide)
  have f : ∀w : Fin 256,(mask 11).testBit w.val=true →
      (w.val%16=6 ∨ w.val%16=10 ∨ w.val%16=14) ∧
      ((mask 0).testBit w.val≠true ↔ w.val.testBit 3=false) ∧
      ((mask 0).testBit w.val≠true → w.val%64=54) := by decide +kernel
  obtain ⟨p,q,r⟩ := f ⟨word (run x 11) a 8,short ..⟩ g.2
  dsimp only at p q r
  have e : Gate (run x 11) a := by
    rw [show (16:Nat)=2^4 from rfl,Port.shrink _ _ _ _ (by decide)] at p
    exact ⟨g.1.phase (by decide),p⟩
  rw [ne_eq,start e,Classical.not_not,word_bit _ _ (show 3<8 by decide)] at q
  rw [ne_eq,start e,Classical.not_not,show (64:Nat)=2^6 from rfl,Port.shrink _ _ _ _ (by decide)] at r
  exact ⟨e,q,r⟩

end Rule30.Coupler.Wicket
