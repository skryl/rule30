import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatSwitch

/-! A 32-tick operation that can complement the passive memory
without losing the distinction between its two values. The port
does not depend on the old value. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray Agree)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 58273

def toggle (b q : Bool) := if b then !q else q

def modifier (b : Bool) := if b then 0x35ff <<< 58258 else (0:Nat)

def change (b q : Bool) := word (ref q) 0 58288 ^^^ modifier b

def prep (b q : Bool) := tape (change b q)

theorem reset (b q : Bool) :
    word (change b q) 32 58288=word (ref (toggle b q)) 0 58288 := by
  cases b <;> cases q <;> decide +kernel

theorem cleared (b q : Bool) :
    Agree 58287 (ray (prep b q) 32) (tape (ref (toggle b q))) := by
  intro j h
  have f := same (reset b q) j h
  rw [physical _ 0,evolve] at f
  exact f

theorem samePort (b q : Bool) :
    Agree 58286 (prep b q) (prep b false) := by
  have g : word (change b q) 0 58287=word (change b false) 0 58287 := by
    cases b <;> cases q <;> decide +kernel
  intro j h
  have f := same g j h
  rw [physical _ 0,physical _ 0,evolve,evolve] at f
  exact f

theorem plain (b q : Bool) (i : Int) (l : 58272≤i) (h : i≤58287) :
    prep b q i=tape (ref q) i := by
  have g : (modifier b).testBit i.toNat=false := by
    have u : modifier b<2^58272 := by cases b <;> decide +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [prep,tape,tape,change,Nat.testBit_xor,g,Bool.xor_false,word,evolve,
    Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true (by omega),Bool.and_true]

theorem firstToggle : prep true false 58271=(!tape low 58271) := by decide +kernel

theorem plainHold : Agree 58287 (prep false false) (tape low) := by
  have g : word (change false false) 0 58288=word low 0 58288 := by decide +kernel
  intro j h
  have e := same g j h
  rw [physical _ 0,physical _ 0,evolve,evolve] at e
  exact e

def shape (b : Bool) (t : Nat) :=
  if t<32 then port (prep b false) t else port (tape low) (t-32)

def present (x : Row) (b : Bool) := ∀t : Nat,t<span → port x t=shape b t

theorem holding {x : Row} (h : present x false) : receives x none := by
  intro t u
  rw [h _ u,shape,pulse]
  rfl

theorem reload {x : Row} {q b : Bool} (s : loaded x q) (h : present x b) :
    loaded (ray x 32) (toggle b q) := by
  have a : interior x (prep b q) :=
    fun i l z => (s i l z).trans (plain b q i (by omega) z).symm
  have v (t : Nat) (l : t<32) : port x t=port (prep b q) t := by
    rw [h _ (Nat.lt_of_lt_of_le l (by unfold span;omega)),shape,if_pos l,port,port,
      (samePort b q).after t 58271 (by decide),(samePort b q).after t 58272 (by decide)]
  exact fun i l r => (step (k:=58287) a v i l r).trans (cleared b q i r)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
