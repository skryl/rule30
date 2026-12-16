import Rule30.PentaMatchMask
import Rule30.PentaVeilRun

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def program : CTS.Program where
  size := 2
  positive := by decide
  rules i := [false,decide (i.val=1)]

def initial (b : Bool) := CTS.initial program (input b)
def tape (b : Bool) := line program (input b)

theorem loop (n : Nat) :
    iterateSource CTS.next (initial true) (n+2)=iterateSource CTS.next (initial true) n :=
  rfl

theorem live : ∀n, ¬CTS.halted (iterateSource CTS.next (initial true) n)
  | 0 => by intro h;cases h
  | 1 => by intro h;cases h
  | n+2 => by rw [loop]; exact live n

theorem halts (b : Bool) : Halts CTS.next CTS.halted (initial b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨4,rfl⟩ rfl
  exact iff_of_false (fun ⟨n,h⟩ => live n h) (by decide)

theorem born (b : Bool) :
    tape b 2=[false,b] ∧ tape b 3=[b] ∧
    tape b 2 = HiddenTile.Ivy.Fifo.table program b.toNat := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem active (b : Bool) (i : Fin 4) : tape b i.val ≠ [] := by
  exact (show ∀ b : Bool,∀i : Fin 4, tape b i.val≠[] by decide +kernel) b i

def raw (b : Bool) := Veil.board q (input b)
theorem actual (b : Bool) : raw b=q.stream (phase b) := by rw [raw,Veil.board,fitted]


end Rule30.Penta.Match
