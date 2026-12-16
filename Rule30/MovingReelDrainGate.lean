import Rule30.MovingReelDrainEdge

/-! A literal three-bit input sits on three actual Queue ranks. The receiver preparation is fixed. -/
namespace Rule30.MovingReel
namespace Drain
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Fast (Clock Top)
open Watched.Control.Motion.Vault hiding frame
open Ruler (frame)

def jacket : Nat := 0x882d840eeb645526966235acb2af44b304df181c815dfa181bc3
def station := 114
def start := Key.tap station-156
def wire : Row := fun i => jacket.testBit (i-start).toNat
def plain := Key.load wire 156 station false
def line (b : Bool) := if b then Retry.toggle plain (start+201) else plain
def bits (b : Bool) := if b then jacket ^^^ 2^201 else jacket

theorem top : Top plain start jacket := by
  intro i
  change run plain 0 _=_
  rw [plain,Key.saved _ _ _ _ _ _ (by unfold start;omega),run,wire,
    show (start+↑i-start).toNat=i by omega]

theorem board (b : Bool) : Top (line b) start (bits b) := by
  cases b
  · exact top
  exact shared.edited top 201

theorem base : Base plain (Queue.Flare.site 0) 47 :=
  Key.initial wire 156 station false (by decide) (by decide)

theorem lower (b : Bool) : Base (line b) (Queue.Flare.site 0) 47 := by
  intro i l
  cases b
  · exact base i l
  rw [line,if_pos rfl,Retry.toggle,if_neg (by have : Queue.Flare.site 0<start+201 := (by decide);omega)]
  exact base i l

theorem opening : Key.Open (run plain 156) station false := Key.opens ..

theorem inheritKey {x y : Row} (h : Key.Open x station false)
    (l : ∀i<Key.tap station,y i=x i) : Key.Open y station false := by
  constructor
  · intro i z
    rw [l i (by unfold Key.tap;omega)]
    exact h.1 i z
  apply Eq.trans _ h.2
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases q : i<17
  · rw [Center.word_bit _ _ q,Center.word_bit _ _ q,l _ (by unfold Key.tap;omega)]
  have f := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt q)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) f),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) f)]

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem receives (b : Bool) :
    Key.Open (run (line b) 156) station false ∧ run (line b) 156 (Key.tap station)=b := by
  have c : shared 156 jacket (bits b)=true := by cases b <;> decide +kernel
  have f : (Ray.walk (bits b) 156).testBit 0=b := by cases b <;> decide +kernel
  have z := shared.prefix top (board b) c (by
    intro i l
    cases b
    · rfl
    rw [line,if_pos rfl,Retry.toggle,if_neg (by omega)])
  constructor
  · apply inheritKey opening
    intro i l
    have u := z (i-156) (by unfold start;omega)
    rw [frame,frame,show i-156+↑(156:Nat)=i by omega] at u
    exact u
  have g := (shared.at (board b) 156).trans f
  rw [frame,show start+↑(156:Nat)=Key.tap station by unfold start;omega] at g
  exact g

end Drain
end Rule30.MovingReel
