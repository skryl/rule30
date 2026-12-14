import Rule30.QuickLibraryBraidRun
import Rule30.QuickLibraryPulseDeckEncoding

/-!
A finite patch between fixed periodic backgrounds. The left tail
repeats the record (true, false) which exchanges address 0 with 1.
Every input bit is literal. The patch contains no address trace.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet
open Pulse (seed)
open Pulse.Deck (box boxed)
open Watched (pack pack_bit)

def rail (s : Tape) (i : Nat) :=
  (initial (s (i/274))).testBit (273-i%274)

def row (a : Bool) (s : Tape) := seed (rail s) (launch a)

def pad (u : List Record) : Tape := fun i => u[i]?.getD (true,false)

def wall : Period where
  bits := List.ofFn fun i : Fin 274 => (initial (true,false)).testBit (273-i.val)
  positive := by rw [List.length_ofFn];decide

def machine := Pulse.Deck.frame wall

def header (a : Bool) := List.ofFn fun i : Fin 32 => (launch a).testBit i.val

def encode (a : Bool) (u : List Record) := box (rail (pad u)) (274*u.length) (header a)

theorem short (a : Bool) (i : Nat) (le : 32≤i) : (launch a).testBit i=false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show launch a<2^32 by cases a <;> decide +kernel)
    (Nat.pow_le_pow_right (by decide) le)

private theorem pack_header (a : Bool) : pack (header a)=launch a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_bit]
  have l : (header a).length=32 := List.length_ofFn
  by_cases h : i<32
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [header,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_eq_none (by omega),short a i (by omega)]
  rfl

theorem encoded (a : Bool) (u : List Record) :
    machine.row (encode a u)=row a (pad u) := by
  have tail (i : Nat) : wall.read i=rail (pad u) (i+274*u.length) := by
    rw [rail,pad,List.getElem?_eq_none (by omega),
      show (i+274*u.length)%274=i%274 by omega]
    simp only [wall,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,Option.getD_none]
  rw [machine,encode,boxed _ _ _ tail,pack_header]
  rfl

theorem loaded (a : Bool) (s : Tape) (n : Nat) : Loaded (row a s) 0 a s n := by
  constructor
  · intro i _
    rw [row,seed,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro i _ k hk
  let z := foot 0 (i+1)+↑k
  have low : z<0 := by unfold z foot;omega
  rw [first,row,seed,if_pos low,rail,show (-1-z).toNat/274=i by unfold z foot;omega,
    show 273-(-1-z).toNat%274=k by unfold z foot;omega]

theorem blank (a : Bool) (s : Tape) (z : Int) (h : 31<z) : row a s z=false := by
  rw [row,seed,if_neg (by omega)]
  exact short a _ (by omega)

variable {x y : Row} {a : Bool} {j r : Int} {s : Tape} {n p : Nat}

theorem Strip.copy (h : Strip x j s p n)
    (eq : ∀ i : Int, -274*↑n≤i → i<0 → y (r+i)=x (j+i)) : Strip y r s p n := by
  intro i hi k hk
  have u := eq (-274*↑(i+1:Nat)+↑k) (by omega) (by omega)
  rw [show foot r (i+1)+↑k=r+(-274*↑(i+1:Nat)+↑k) by unfold foot;omega,u,
    show j+(-274*↑(i+1:Nat)+↑k)=foot j (i+1)+↑k by unfold foot;omega]
  exact h i hi k hk

theorem Loaded.copy (h : Loaded x j a s n)
    (eq : ∀ i : Int, -274*↑n≤i → i<32 → y (r+i)=x (j+i)) : Loaded y r a s n := by
  refine ⟨?_,h.strip.copy (fun i lo hi => eq i lo (by omega))⟩
  intro i hi
  rw [eq _ (by omega) (by omega)]
  exact h.header _ hi

/-- Change one physical site of a live address. This comparison
does not drive the autonomous orbit in Loaded.feedback. -/
def set (x : Row) (j : Int) (v : Bool) : Row := fun i =>
  if i=j+7 then !v else x i

theorem Live.set (h : Live x j a s n) (v : Bool) :
    Live (Braid.set x j v) j v s n := by
  refine ⟨?_,h.strip.copy (by intro i lo hi;rw [Braid.set,if_neg (by omega)])⟩
  intro i hi
  rw [Braid.set,tag_bits]
  by_cases u : i=7
  · rw [if_pos u,if_pos (by omega)]
  rw [if_neg u,if_neg (by omega),←h.address i hi,tag_bits,if_neg u]

theorem complete (a : Bool) (u : List Record) (k : Nat) :
    let x := machine.row (encode a u)
    let y := run x (12+192*k)
    let p : Int := 12-82*↑k
    run x (204+192*k) (p-82+7)=if y (p+7) then y (p-11) else y (p-79) := by
  rw [encoded]
  simpa only [Int.zero_add] using (loaded a (pad u) (k+1)).feedback (k:=k) (by omega)

end Rule30.Quick.Seven.Library.Braid
