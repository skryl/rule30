import Rule30.PentaBridgeTaps
import Rule30.PentaVeilRun

/-! A fixed three-command table. One active original command on either
input appends the singleton. A zero empties the tape at the next command.
A one enters a permanent cycle at the same cyclic pointer. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def input (b : Bool) : Word := [!b,b]
def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := match i.val with
    | 0 => [false]
    | 1 => [true]
    | _ => [false,false,true]

def initial (b : Bool) := CTS.initial program (input b)
def tape (b : Bool) := line program (input b)

theorem loop (n : Nat) :
    iterateSource CTS.next (initial true) (n+5)=iterateSource CTS.next (initial true) (n+2) :=
  rfl

theorem live : ∀n, ¬CTS.halted (iterateSource CTS.next (initial true) n)
  | 0 => by intro h;cases h
  | 1 => by intro h;cases h
  | 2 => by intro h;cases h
  | 3 => by intro h;cases h
  | 4 => by intro h;cases h
  | n+5 => by rw [loop];exact live (n+2)

theorem halts (b : Bool) : Halts CTS.next CTS.halted (initial b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨3,rfl⟩ rfl
  exact iff_of_false (fun ⟨n,h⟩ => live n h) (by decide)

theorem born (b : Bool) : tape b 2=[b] ∧
    tape b 2=HiddenTile.Ivy.Fifo.table program b.toNat := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem active (b : Bool) (i : Fin 3) : tape b i.val ≠ [] := by
  exact (show ∀ b : Bool,∀i : Fin 3, tape b i.val≠[] by decide +kernel) b i

/-- Calibrated phases. The given length is two. -/
def phase (b : Bool) : Nat := if b then 201 else 176
def raw (b : Bool) := q.stream (phase b)
def rawBits (b : Bool) : Nat := if b then 371647677 else 369101182

theorem cropped (b : Bool) : Top (raw b) (-27) (rawBits b) := by
  have h := start.run (q.P*phase b)
  rw [q.offset,Nat.zero_add,stepSize,
    show Ray.walk seed (8*phase b)=rawBits b by cases b <;> decide +kernel] at h
  exact h

def key (b : Bool) : Veil.Key := Veil.mask q 2 (phase b)
def value (b : Bool) : Nat → Bool
  | 0 => !b
  | 1 => b
  | _ => !b

theorem masks (b : Bool) (i : Fin 3) : key b i.val=value b i.val := by
  let j := 27-dist i.val
  have f : -27+(j:Int)= -↑(dist i.val) := by
    have v : dist i.val≤27 := (show ∀z : Fin 3,dist z.val≤27 by decide) i
    unfold j;omega
  have e := (cropped b).run (q.P*Veil.off 2 i.val) j
  rw [f,raw,q.offset,stepSize] at e
  rw [key,Veil.mask,taps i,e]
  exact (show ∀c : Bool,∀z : Fin 3,
    (Ray.walk (rawBits c) (8*Veil.off 2 z.val)).testBit (27-dist z.val)=
      value c z.val by decide +kernel) b i

theorem loaded (b : Bool) : Veil.Loaded q (input b) (phase b) := by
  intro i l
  change i<2 at l
  rcases i with _|_|i
  · exact masks b 0
  · exact masks b 1
  omega

end Rule30.Penta.Bridge
