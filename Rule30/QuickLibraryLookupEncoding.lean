import Rule30.QuickLibraryLookupSeed

/-!
The western background repeats one blank table cell. The eastern
background is all zero. Only the finite patch varies with the input.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Watched (pack pack_bit)
open Pulse.Deck (box boxed)

def wall : Period where
  bits := List.ofFn fun i : Fin 96 => (Pace.Tile.cell false).init.testBit (95-i.val)
  positive := by rw [List.length_ofFn];decide

def machine := Pulse.Deck.frame wall

def west (n : Nat) := (-low n).toNat

def east (n : Nat) := (origin n+32).toNat

def block (x : Row) (n : Nat) := List.ofFn fun i : Fin (east n) => x (↑i.val)

def encode (a : Bool) (s : List Record) (p : Table) :=
  let x := row a s p
  box (Cap.lower x) (west s.length) (block x s.length)

private theorem pack_block (a : Bool) (s : List Record) (p : Table) :
    let x := row a s p
    Pulse.seed (Cap.lower x) (pack (block x s.length))=x := by
  simp only
  funext i
  rw [Pulse.seed]
  split
  · rw [Cap.lower,show -1-↑(-1-i).toNat=i by omega]
  rw [pack_bit]
  have l : (block (row a s p) s.length).length=east s.length := List.length_ofFn
  by_cases b : i.toNat<east s.length
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [block,List.getElem_ofFn,Option.getD_some,show (↑i.toNat:Int)=i by omega]
  rw [List.getElem?_eq_none (by omega),blank a s p i (by unfold east at b;omega)]
  rfl

theorem background (a : Bool) (s : List Record) (p : Table) (j : Nat) :
    wall.read j=Cap.lower (row a s p) (j+west s.length) := by
  have lo : low s.length≤0 := by unfold low capacity;omega
  rw [Cap.lower,show -1-↑(j+west s.length:Nat)=low s.length-1-↑j by unfold west;omega]
  simp only [row]
  rw [if_neg (by unfold origin;omega),if_neg (by omega),extend,if_pos (by omega),
    show ((low s.length-1-↑j-low s.length)%96).toNat=95-j%96 by omega]
  simp only [wall,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]

theorem encoded (a : Bool) (s : List Record) (p : Table) :
    machine.row (encode a s p)=row a s p := by
  rw [machine,encode,boxed _ _ _ (background a s p)]
  exact pack_block a s p

end Rule30.Quick.Seven.Library.Braid.Lookup
