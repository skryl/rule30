import Rule30.ComplexityPermuteSweep
import Rule30.ComplexitySharedIndex

/-! A switch asks for a permutation when disabled and a possibly
different permutation when enabled. Both are powers of the same hue.
Thirteen commands suffice using only constants and copies of the
enable bit, even for a negative test. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {α : Type}

abbrev Sign := Fin 3

def mark (p q : Bool) : Sign :=
  if p then (if q then 0 else 1) else (if q then 2 else 0)

def use (m : Mode) (h : Hue) (s : Sign) (i : Cell) : Cell :=
  pair m h (decide (s=1)) (decide (s=2)) i

theorem normalize (m : Mode) (h : Hue) (p q : Bool) (i : Cell) :
    use m h (mark p q) i=pair m h p q i := by
  cases p <;> cases q <;> try rfl
  exact (cancel m h i).symm

/-- Nine ordered pairs of signs for each mode and each hue. -/
def codes : Array Nat := #[
  0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,
  0x2001595,0x201595,0x201595,0xa60065,0x2a62065,0x2a62065,0xa60065,0x2a62065,0x2a62065,
  0x2001595,0x2608595,0x2608595,0x2006529,0x2004521,0x2004521,0x2006529,0x2004521,0x2004521,
  0x2001595,0x504925,0x504925,0x2929,0x2806119,0x2806119,0x2929,0x2806119,0x2806119,
  0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,
  0x2001595,0x250a195,0x851590,0x52520,0x2105119,0x4515a0,0x2005929,0x2205129,0x2204925,
  0x2001595,0x851590,0x250a195,0x2005929,0x2204925,0x2205129,0x52520,0x4515a0,0x2105119,
  0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,
  0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,
  0x2001595,0x2811596,0x2811596,0x2626,0x2920286,0x2920286,0x2626,0x2920286,0x2920286,
  0x2001595,0x2588195,0x2588195,0x2006526,0x2004524,0x2004524,0x2006526,0x2004524,0x2004524,
  0x2001595,0x1148245,0x1148245,0x9a0065,0x2028465,0x2028465,0x9a0065,0x2028465,0x2028465,
  0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,
  0x2001595,0x2418596,0x811594,0x12524,0x2814596,0x4115a4,0x2005626,0x2418566,0x2004425,
  0x2001595,0x811594,0x2418596,0x2005626,0x2004425,0x2418566,0x12524,0x4115a4,0x2814596,
  0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595,0x2001595
]

def packed (m : Mode) (h : Hue) (a b : Sign) :=
  codes[36*m.val+9*h.val+3*a.val+b.val]!

def select {β : Type} (z o x : β) (m : Mode) (h : Hue) (a b : Sign) (j : Nat) : β :=
  match ((packed m h a b) >>> (2*j)) % 4 with
  | 0 => z
  | 1 => o
  | _ => x

def gate (m : Mode) (h : Hue) (a b : Sign) (x : Pin α) : Plan α :=
  (List.range 13).map (select .z .o x m h a b)

theorem exactBits (m : Mode) (h : Hue) (a b : Sign) (x : Bool) (i : Cell) :
    Finger.result ((List.range 13).map (select false true x m h a b)) i =
      use m h (if x then b else a) i := by
  decide +revert +kernel

theorem control (m : Mode) (h : Hue) (a b : Sign) (x : Pin α) (v : α → Bool) (i : Cell) :
    execute v (gate m h a b x) i=use m h (if load v x then b else a) i := by
  have e : load v ∘ select .z .o x m h a b=select false true (load v x) m h a b := by
    funext j
    simp only [Function.comp_apply,select]
    generalize (((packed m h a b) >>> (2*j)) % 4)=k
    rcases k with (_|_|k) <;> rfl
  rw [gate,execute,List.map_map,e,exactBits]

theorem thirteen (m : Mode) (h : Hue) (a b : Sign) (x : Pin α) :
    (gate m h a b x).length=13 := by simp [gate]

theorem short (m : Mode) (h : Hue) (a b : Sign) (x : Pin α) :
    Shared.Reads (gate m h a b x) (select .z .o x m h a b) := by
  intro i hi
  rw [thirteen] at hi
  simp only [gate,List.getElem?_map,List.getElem?_range hi,Option.map_some]
  rfl

end Rule30.Complexity.Uniform.Route.Permute.Link
