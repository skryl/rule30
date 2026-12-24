import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionCommand

/-! A common finite loading with six literal inputs, or the
same contact within any larger initial row. The last operation
can be chosen independently of the stored result. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Carrier (ray)

def seed (a b c d e f : Bool) : Row := fun j =>
  if j=482603 then f else if j=482604 then e else input a b c d j

theorem installed (a b c d e f : Bool) : Packet (seed a b c d e f) a b c d e f := by
  refine ⟨?_,rfl,rfl⟩
  intro i h l
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem finite (a b c d e f : Bool) (j : Int) (l : j<0 ∨ 603583<j) :
    seed a b c d e f j=false := by
  rw [seed,if_neg (by omega),if_neg (by omega)]
  exact Terminal.finite _ _ _ _ _ l

theorem literal (a b c d e f : Bool) :
    let x := seed a b c d e f
    x 482607=a ∧ x 482606=b ∧ x 603581=c ∧ x 603578=d ∧ x 482604=e ∧ x 482603=f := by
  obtain ⟨p,q,r,s⟩ := Terminal.literal a b c d
  exact ⟨p,q,r,s,rfl,rfl⟩

theorem localize {x : Row} {a b c d e f : Bool}
    (h : ∀j : Int,482603≤j → j≤603583 → x j=seed a b c d e f j) :
    Packet x a b c d e f := by
  have g := installed a b c d e f
  exact ⟨fun j p q => (h j (by omega) q).trans (g.core _ p q),
    (h 482604 (by decide) (by decide)).trans g.mode,
    (h 482603 (by decide) (by decide)).trans g.operand⟩

theorem commands (a b c d e m : Bool) :
    let x := seed a b c d e (m ^^ b)
    ray x 8 603583=(c && d) ∧
    ray x 60488 603583=(a ^^ ray x 8 603583) ∧
    ray x 60489 603583=(if b then a else ray x 8 603583) ∧
    ray x 60490 603583=(m ^^ (e || ray x 60489 603583)) := by
  have g := installed a b c d e (m ^^ b)
  refine ⟨computed g.core,mix g.core,store g.core,?_⟩
  dsimp only
  rw [reuse g,Bool.xor_assoc m b b,Bool.xor_self,Bool.xor_false]

theorem original (a b c d : Bool) :
    Packet (input a b c d) a b c d false true := by
  refine ⟨fun _ _ _ => rfl,?_,?_⟩
  · rw [fixed _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  rw [fixed _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem branch (a b c d : Bool) :
    let x := input a b c d
    ray x 60489 603583=(if b then a else c && d) ∧
    ray x 60490 603583=((!b) ^^ ray x 60489 603583) ∧
    Clock.Tap x 16 (if first x then (if ray x 60489 603583 then 645655 else 634886)
      else 527724) := by
  have g := original a b c d
  have h := store g.core
  rw [computed g.core] at h
  refine ⟨h,?_,?_⟩
  · dsimp only
    rw [reuse g,Bool.true_xor,Bool.false_or]
  dsimp only
  rw [h,(values a b c d).1]
  have t := Terminal.computed a b c d
  rw [address] at t
  cases a <;> cases b <;> exact t

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
