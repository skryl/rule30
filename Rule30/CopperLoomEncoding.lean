import Rule30.CopperLoomStream

/-! A fixed encoding from the raw X/Y choices to a finite patch. Operations are lexical parsing, length measurement and four disjoint bit toggles. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open HiddenTile.Ivy.Fifo (Word)

def western : Period where
  bits := List.ofFn fun i : Fin 143 => bit (37-↑i.val)
  positive := by rw [List.length_ofFn];decide

def eastern : Period where
  bits := List.ofFn fun i : Fin 143 => bit (38+↑i.val)
  positive := by rw [List.length_ofFn];decide

def stride (k m : Nat) := 286*(k+m+1)
def image (k m : Nat) := List.ofFn fun i : Fin (stride k m) => line k m i.val

def encoding : Encoding where
  left := western
  right := eastern
  start _ := 0
  data u := image (station (measure u).1) (station (measure u).2)

theorem extent (u : Word) :
    (encoding.data u).length=stride (station (measure u).1) (station (measure u).2) :=
  by simp only [encoding,image,List.length_ofFn]

theorem still (k m : Nat) (z : Int) (l : z<0 ∨ ↑(stride k m)≤z) :
    line k m z=bit (38+z) := by
  rw [line,left,right,decide_eq_false (by unfold base;unfold stride at l;omega),
    decide_eq_false (by unfold base;unfold stride at l;omega),Bool.xor_false,Bool.xor_false]
  rfl

theorem row (u : Word) : encoding.row u=line (station (measure u).1) (station (measure u).2) := by
  funext z
  rw [Encoding.row]
  dsimp only [encoding,image]
  split
  · rename_i l
    rw [still _ _ _ (.inl l)]
    simp only [western,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show ↑(z-0).toNat=z by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [still _ _ _ (.inr (by omega))]
  simp only [eastern,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact same (by unfold stride at *;omega)

theorem installed (i j : Nat) : encoding.row (joined i j)=field i j := by
  rw [row,parsed];rfl

theorem directXY (i j : Nat) :
    let u := joined i j
    let x := encoding.row u
    (Depth.stops (load u) ↔ fires x) ∧
    (i=j → First (double (trace x 2)) (deadline (depth i))) ∧
    (i≠j → Quiet (trace x 2)) := by
  dsimp only
  rw [installed,separated]
  have z := sensed (x:=field i j) i j (fun _ _ => rfl)
  exact ⟨z.1,fun g => (z.2.1 g).first,z.2.2⟩

/-- Even allowing arbitrary answers outside this family, no finite-state
single-pass reader can decide the outcomes from the X/Y input stream. -/
theorem separatedNonregular (n : Nat) (step : Fin n → Bool → Fin n) (q : Fin n)
    (accept : Fin n → Prop) :
    ¬∀i j,accept ((joined i j).foldl step q) ↔ fires (encoding.row (joined i j)) := by
  intro h
  refine Depth.infinite n _ (Depth.separate step q accept Depth.bitPrefix
    (fun j => gap++Depth.bitSuffix j) ?_)
  intro i j
  change accept ((joined i j).foldl step q) ↔ i=j
  rw [h,←(directXY i j).1,separated]

end Rule30.Copper.Loom
