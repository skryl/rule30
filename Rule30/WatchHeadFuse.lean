import Rule30.Quad.GliderCone
import Rule30.Cook

/-!
A two-input Rule 30 tile with a designated register at offset 208.
The two data words occupy disjoint intervals of the initial tile.
A normal tile returns after fifteen ticks. Joint activation changes
its return word, with the register the highest changed ray.
-/
namespace Rule30.HeadFuse
open Packet Plan.Packed

structure Pair where
  d : Bool
  u : Bool
  deriving DecidableEq

def idle : Pair := ⟨false,false⟩
def Pair.high (b : Pair) := b.d && b.u

def common := 0x36af0130d34bfac811a5fd658a34bfacb14697f5962
def data (u : Bool) := if u then 0xc7443649e6 else 0x70c9403411
def program (d : Bool) := if d then 0x23241221 else 0x9e8a183
def tile (b : Pair) := common + (data b.u <<< 170) + (program b.d <<< 210)

def seed (b : Pair) := join 1 240 (tile b) common
def changed (b : Pair) := if b.high then tile b ^^^ (0x6f3 <<< 198) else tile b
def marker : Nat := 0x886
def word := List.ofFn fun k : Fin 14 => marker.testBit k.val

theorem wordBits :
    word=[false,true,true,false,false,false,false,true,false,false,false,true,false,false] := by
  decide +kernel

theorem partialReturn (b : Pair) : agree 240 (evolve (seed b) 15) (changed b)=true := by
  cases b;decide +revert +kernel

theorem initial (b : Pair) :
    agree 170 (tile b) common=true ∧ (tile b).testBit 208=true ∧
    (tile b).testBit 209=b.u ∧ (tile b).testBit 210=true := by
  cases b;decide +revert +kernel

theorem operands (b : Pair) :
    (evolve (seed b) 1).testBit 208=false ∧
    (evolve (seed b) 1).testBit 209=(!b.u) ∧
    (evolve (seed b) 1).testBit 210=b.d := by
  cases b;decide +revert +kernel

theorem release (b : Pair) :
    (changed b).testBit 208=(!b.high) ∧
    agree 31 (changed b >>> 209) (tile b >>> 209)=true ∧
    (b.high=true → agree 14 (changed b >>> 208) marker=true) := by
  cases b;decide +revert +kernel

/-- Bit i survives if the first n bits beginning at i match. -/
def mask (m z : Nat) : Nat → Nat
  | 0 => ones 240
  | n+1 =>
    let v := z >>> n
    mask m z n &&& (if m.testBit n then v else v ^^^ ones 240)

theorem matched (m z n i : Nat) (l : i<240)
    (h : ∀ k<n,z.testBit (i+k)=m.testBit k) :
    (mask m z n).testBit i=true := by
  induction n with
  | zero => simp [mask,l]
  | succ n ih =>
    have e := h n (by omega)
    rw [mask,Nat.testBit_and,ih (fun k a => h k (by omega)),Bool.true_and]
    cases f : m.testBit n <;> simp [f,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.add_comm n i,e,l]

set_option maxHeartbeats 2000000 in
theorem blank (b : Pair) (t : Fin 15) : mask marker (evolve (seed b) t.val) 14=0 := by
  cases b;decide +revert +kernel

end Rule30.HeadFuse
