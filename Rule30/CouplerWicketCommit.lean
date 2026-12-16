import Rule30.CouplerWicket

/-! A release puts the first disagreement two sites east at
the next tick. Every compatible suffix has the same mark. -/
namespace Rule30.Coupler.Wicket
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false

def active (w : Nat) := (w%16=6 ∧ w.testBit 4=true) ∨
  (w%16=14 ∧ (w.testBit 4=false ∨ (w.testBit 5=false ∧ w.testBit 6=false)))

private instance (w : Nat) : Decidable (active w) := by unfold active;infer_instance

private theorem table : ∀w : Fin 128,active w.val →
    let z := Center.driven w.val (bit 1)%64
    z.testBit 0=bit 41 ∧ z.testBit 1=bit 42 ∧ z.testBit 2≠bit 43 ∧
      TrackFront.cost 43 (z.testBit 3) (z.testBit 4) (z.testBit 5)=28 := by decide +kernel

variable {x : Row} {a q : Int}

theorem commit (h : Gate x a) (f : fire x a) (e : (q+(a+2))%143=43) :
    Spot (step x) q (a+2) ∧ TrackFront.mark (step x) q (a+2)=28 := by
  have b : Base (step x) a 41 := by
    have d := h.1.next (d:=false) (by right;left;decide)
    rw [show back false=0 from rfl,Int.sub_zero] at d
    exact d
  have y : active (word x a 7) := by
    rw [active,show 16=2^4 by decide,Port.shrink _ _ _ _ (by decide),
      word_bit _ _ (show 4<7 by decide),word_bit _ _ (show 5<7 by decide),word_bit _ _ (show 6<7 by decide)]
    exact f
  have g := table ⟨word x a 7,short ..⟩ y
  have v : word (step x) a 6=Center.driven (word x a 7) (bit 1)%64 := by
    have r := Center.Masks.word_next x (a-1) 6
    rw [Int.sub_add_cancel,h.1 _ (by omega),show 2+(a-1-a)=1 by omega] at r
    exact r
  dsimp only at g
  rw [←v,word_bit _ _ (show 0<6 by decide),word_bit _ _ (show 1<6 by decide),
    word_bit _ _ (show 2<6 by decide),word_bit _ _ (show 3<6 by decide),
    word_bit _ _ (show 4<6 by decide),word_bit _ _ (show 5<6 by decide)] at g
  norm_cast at g
  simp only [Int.add_zero] at g
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i r
    rcases (show i<a ∨ i=a ∨ i=a+1 by omega) with l|rfl|rfl
    · rw [b i l];apply same;omega
    · rw [g.1];apply same;omega
    rw [g.2.1];apply same;omega
  · rw [same (j:=43) (by omega)]
    exact g.2.2.1
  rw [TrackFront.mark,TrackFront.rate,show a+2+1=a+3 by omega,show a+2+2=a+4 by omega,
    show a+2+3=a+5 by omega]
  have z := g.2.2.2
  unfold TrackFront.cost at z ⊢
  rw [e]
  exact congrArg Int.ofNat z

end Rule30.Coupler.Wicket
