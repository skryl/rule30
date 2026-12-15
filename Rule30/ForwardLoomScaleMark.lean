import Rule30.Simulation
import Rule30.ForwardLoomWeaveResult

/-! The stationary marker ends in a word absent from every
pair of consecutive unperturbed Weave blocks. -/
namespace Rule30.ForwardLoom.Scale
open HiddenTile Weave
open Weave.Block
open Ruler (frame)

def mark : Nat := 0x146d26657d986d44
def key : Nat := 0xa3693

def detector : Detector where
  start := -64
  pattern := List.ofFn fun i : Fin 65 => mark.testBit i.val
  nonempty := by simp

theorem fires (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ Strip (frame x t) (-64-↑t) 65 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    rw [frame,show (-64:Int)-↑t+↑i+↑t= -64+↑i by omega]
    exact h ⟨i,by simp;omega⟩
  intro h i
  have l : i.val<65 := i.isLt
  have g := h i.val l
  rw [frame,show (-64:Int)-↑t+↑i.val+↑t= -64+↑i.val by omega] at g
  exact g

theorem last {x : Row} {a : Int} (h : Strip x (a-64) 65 mark) :
    Strip x (a-23) 24 key := by
  intro i hi
  rw [show a-23+↑i=a-64+↑(41+i) by omega,h _ (by omega),
    show key=mark>>>41 by decide,Nat.testBit_shiftRight]

def mask (z n : Nat) : Nat → Nat
  | 0 => 2^n-1
  | i+1 =>
    let v := mask z n i
    let m := v &&& (z >>> i)
    if key.testBit i then m else v ^^^ m

theorem keep {z n i k : Nat} (a : k<n)
    (h : ∀ j<i,z.testBit (j+k)=key.testBit j) : (mask z n i).testBit k=true := by
  induction i with
  | zero =>
    rw [mask,Nat.testBit_two_pow_sub_one]
    simp [a]
  | succ i ih =>
    have b := ih fun j hj => h j (by omega)
    have c := h i (by omega)
    rw [mask]
    split <;> simp_all only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor,
      Bool.true_and,Bool.true_xor,Bool.not_false,Bool.not_eq_true]

def link (b c : Block) (p : Nat) :=
  2^23*field b p+(field c (p+skew b) >>> (span c-23))

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000 in
theorem absent (b c : Block) : ∀ p : Fin 34, mask (link b c p.val) (span b) 24=0 := by
  cases b <;> cases c <;> decide +kernel

theorem excludes (b c : Block) (p : Nat) {i : Nat} (a : i<span b)
    (h : ∀ j<24,(link b c p).testBit (j+i)=key.testBit j) : False := by
  have v := keep a h
  have e := absent b c ⟨p%34,by omega⟩
  dsimp only [link,field] at e
  rw [Nat.mod_mod,show (p%34+skew b)%34=(p+skew b)%34 by omega] at e
  rw [show mask (link b c p) (span b) 24=0 from e] at v
  simp at v

end Rule30.ForwardLoom.Scale
