import Rule30.ForwardLoomEscortDuel

/-! The counts in two independent operands are compared in
the direction selected by a live Queue launch. -/
namespace Rule30.SparseTag.Tuned.Escort
open ForwardLoom
open ForwardLoom.Scale (detector)
open ForwardLoom.Weave (Script)
open Duel (raw)

variable (m : Nat) (w : Script) (k : Nat) (u v : Bits) (b : Bool)

theorem parsed (i : Nat) (y : Bits) :
    let c := meter m w k b
    c.parse (c.row (age (Duel.size m m))) (3*i) y=true ↔
      b=true ∧ i=Duel.index m m ∧ y=output (Duel.size m m) := by
  dsimp only
  have h : raw m m b=reference (Duel.size m m) ↔ b=true := by
    rw [identifies,and_iff_right (show m=middle (Duel.size m m) by unfold Duel.size middle;omega)]
  rw [←h]
  apply (meter m w k b).isolated (w:=raw m m b) rfl (central m m)
  · rw [reference,Duel.length,dimensions]
    unfold Duel.index
    omega
  rw [Duel.length]
  unfold Duel.index
  omega

def install := row m (Scale.compare u v) v.length b
def changedPin := edit m (Scale.compare u v) v.length b

theorem direction : detector.eventually (install m u v b) ↔ u.count b<v.count b := by
  rw [install,result,Scale.test]

theorem reversed :
    detector.eventually (changedPin m u v b) ↔ u.count (!b)<v.count (!b) := by
  rw [changedPin,changed,Scale.test]

theorem eitherWay (h : u.length=v.length) :
    (detector.eventually (install m u v true) ↔ u.count true<v.count true) ∧
    (detector.eventually (install m u v false) ↔ v.count true<u.count true) := by
  have a := Scale.counts u true
  have c := Scale.counts v true
  simp only [Bool.not_true] at a c
  rw [direction,direction]
  exact ⟨Iff.rfl,by omega⟩

theorem special :
    (detector.eventually (install m [false] [true] b) ↔
      Reaches (CTS.initial program (raw m m b))) ∧
    (detector.eventually (changedPin m [false] [true] b) ↔
      ¬Reaches (CTS.initial program (raw m m b))) := by
  rw [direction,reversed,Duel.source]
  cases b <;> simp

end Rule30.SparseTag.Tuned.Escort
