import Rule30.CopperChordResult
import Rule30.CouplerCopyVeto

/-! An isolated upper one sends the ordinary low-trigger packet after one additional Rule 30 update. All cells to its east are arbitrary. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096
open Packet
def stock : Nat := 0x300f8f82

def Plate (x : Row) (d : Int) := Lower x d 3 ∧ Has x (d+1) 31 stock

variable {x : Row} {d : Int}

theorem Plate.tick (h : Plate x d) : Coupler.Panel (step x) d ∧
    step x (d+31)=(!x (d+32)) := by
  have z := h.2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,show stock.testBit 0=false by decide] at z
  have upper (i : Nat) (e : i≤31) :
      x (d+↑i)=(0x601f1f04:Nat).testBit i := by
    cases i with
    | zero => rw [Int.natCast_zero,Int.add_zero,h.1.current];rfl
    | succ i =>
      rw [show d+↑(i+1:Nat)=d+1+↑i by omega,←h.2 i (by omega)]
      change stock.testBit i=(stock <<< 1).testBit (i+1)
      rw [Nat.testBit_shiftLeft]
      simp
  refine ⟨⟨h.1.next (fun v => Bool.false_ne_true (z.trans v.2)),?_⟩,?_⟩
  · have test : ∀i : Fin 30,
        let v := (0x601f1f04:Nat)
        localRule (v.testBit i.val) (v.testBit (i.val+1)) (v.testBit (i.val+2)) =
          Coupler.stock.testBit i.val := by decide +kernel
    intro i e
    rw [step,show d+1+↑i-1=d+↑i by omega,
      show d+1+↑i=d+↑(i+1:Nat) by omega,
      show d+↑(i+1:Nat)+1=d+↑(i+2:Nat) by omega,upper _ (by omega),
      upper _ (by omega),upper _ (by omega)]
    exact (test ⟨i,e⟩).symm
  rw [step,show d+31-1=d+↑(30:Nat) by omega,show d+31+1=d+32 by omega,
    show d+31=d+↑(31:Nat) by omega,upper _ (by decide),upper _ (by decide)]
  change localRule true false _=_
  cases x (d+32) <;> rfl

end Rule30.Copper.Chant
