import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinPins

/-! Before contact the computed memory bit is recoverable on
every tick. In particular, the incoming operation sees exactly
that bit as the old target. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray Agree)

theorem clear (a b c d : Bool) (t : Nat) (j : Int) (l : 53204+2*↑t<j) :
    ray (input a b c d) t j=ray (input false false c d) t j := by
  induction t generalizing j with
  | zero =>
    have e : input a b c d j=input false false c d j := by
      by_cases f : j=58285
      · subst j;exact (prepared a b c d).third.trans (prepared false false c d).third.symm
      by_cases g : j=58284
      · subst j;exact (prepared a b c d).fourth.trans (prepared false false c d).fourth.symm
      exact (fixed _ _ _ _ _ (by omega) (by omega) f g).trans
        (fixed _ _ _ _ _ (by omega) (by omega) f g).symm
    simpa [ray,Rule30.run] using e
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def tone (t : Nat) := (evolve low (t%16)).testBit 58287

private theorem reference : ∀q : Bool,∀r : Fin 16,
    (evolve (ref q) r.val).testBit 58287=((evolve low r.val).testBit 58287 ^^ q) := by
  decide +kernel

theorem stable (c d : Bool) (t : Nat) (l : 3≤t) :
    ray (input false false c d) t 58287=(tone t ^^ nor c d) := by
  let q := nor c d
  have e := remain (i:=58287) (aligned c d) l (↑(58287:Nat)) (by decide)
  have a : 58287<dest q := by unfold dest;split <;> omega
  have b := period (verify _ _ _ (accepted q)) 58287 (t/16) (t%16) a
  rw [Nat.mod_add_div,atRay (ref q) (t%16)] at b
  exact e.trans (b.trans (reference q ⟨t%16,by omega⟩))

theorem readable (a b c d : Bool) (t : Nat) (l : 3≤t) (h : t≤2541) :
    let x := input a b c d
    ray x t 58287=(tone t ^^ ray x 3 58287) := by
  dsimp only
  rw [clear _ _ _ _ t _ (by omega),stable _ _ t l,(prepared a b c d).east]

theorem old (a b c d : Bool) :
    ray (input a b c d) 2541 58287=ray (input a b c d) 3 58287 := by
  have h := readable a b c d 2541 (by decide) (by decide)
  have e : tone 2541=false := by decide +kernel
  dsimp only at h
  exact h.trans ((show ∀y z : Bool,y=false → (y ^^ z)=z by decide) _ _ e)

theorem hold (c d : Bool) (t : Nat) (l : 0<t) :
    ray (input false false c d) (16*t) 58287=nor c d := by
  have e := stable c d (16*t) (by omega)
  have g : tone (16*t)=false := by
    rw [tone,Nat.mul_mod_right]
    decide +kernel
  rwa [g,Bool.false_xor] at e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
