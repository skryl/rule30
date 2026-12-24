import Rule30.CouplerStripeSelectFilterTable
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutUniform

/-! When the program input survives the conditional write, the registered difference forces arbitrarily large periodic families of fresh decisions on that same pair of runs. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap span installed)
open Rule30.WriteChain.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow

def signal (xs : List Op) (n : Nat) (w : Degree.Word) (b a : Bool) :=
  decision n w (Latch.result xs (a,b))

def timing (xs : List Op) (n : Nat) := Query.visit (date xs n) n 0

theorem together (xs : List Op) (n : Nat) (w : Degree.Word) (b : Bool)
    (g : signal xs n w b false≠signal xs n w b true) :
    Fanout.Coupled (patch xs n w (false,b)) (patch xs n w (true,b))
      (tap n) (timing xs n) (2*2^n) := by
  let x := patch xs n w (false,b)
  let y := patch xs n w (true,b)
  let t := timing xs n
  have p : installed x t n w (signal xs n w b false) := execute xs n w (false,b) 0
  have q : installed y t n w (signal xs n w b true) := execute xs n w (true,b) 0
  constructor
  · constructor
    · intro s h
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
      have a := Strip.Head.Train.Compare.Order.Bridge.Bank.persist p q i
      change (ray x (t+i) (tap n) ^^ ray y (t+i) (tap n))=_ at a
      intro e
      change ray x (t+i) (tap n)=ray y (t+i) (tap n) at e
      rw [e,Bool.xor_self] at a
      exact g ((show ∀u v : Bool,false=(u ^^ v) → u=v by decide) _ _ a)
    intro s h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2*(2*2^n)=Strip.Head.Train.Compare.Order.Bridge.Bank.span n by
      unfold Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega,Nat.add_assoc]
    exact Strip.Head.Train.Compare.Order.Bridge.Bank.flips p i
  intro s h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  intro j l
  exact (Strip.Head.Train.Compare.Order.Bridge.Bank.follows p i j l).trans
    (Strip.Head.Train.Compare.Order.Bridge.Bank.follows q i j l).symm

theorem copies (xs : List Op) (n : Nat) (w : Degree.Word) (b : Bool)
    (g : signal xs n w b false≠signal xs n w b true) (r count : Nat) :
    let k := 2*2^n
    let m := Fanout.depth k r count
    ∃t, Fanout.settle (timing xs n) k r m≤t ∧ ∃f,
      Fanout.Uniform (patch xs n w (false,b)) (patch xs n w (true,b))
        (tap n) (pin xs n) k r m count t f := by
  obtain ⟨t,h,_,z⟩ := Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout.copies
    (together xs n w b g) (one xs n w b) r count
  exact ⟨t,h,z⟩

theorem test (n : Nat) (w : Degree.Word) (b : Bool) :
    (signal [.set] n w b false≠signal [.set] n w b true) ↔
      (Degree.command n w || b)=true := by
  unfold signal decision
  simp only [Latch.result,Latch.act,Latch.addr,Latch.value]
  cases Degree.command n w <;> cases b <;> decide

end Rule30.WriteChain.Select.Filter
