import Rule30.QuickLibraryPaceAlarm
import Rule30.QuickLibraryBraidStop

/-!
A finite patch between alternating and blank half-lines. The same
detector and backgrounds work at every threshold and every length.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Watched (pack pack_bit)
open Pulse.Deck (box boxed)

def west (n c : Nat) := 6*capTime n c-1

def east (n c : Nat) := (top n c+32).toNat

def block (x : Row) (n c : Nat) := List.ofFn fun i : Fin (east n c) => x (↑i.val)

def machine := Pulse.Deck.Cap.machine

def encode (a : Bool) (s : List Record) (c : Nat) :=
  let x := seed a s c
  box (Cap.lower x) (west s.length c) (block x s.length c)

private theorem pack_block (a : Bool) (s : List Record) (c : Nat) :
    let x := seed a s c
    Pulse.seed (Cap.lower x) (pack (block x s.length c))=x := by
  simp only
  funext i
  rw [Pulse.seed]
  split
  · rw [Cap.lower,show -1-↑(-1-i).toNat=i by omega]
  rw [pack_bit]
  have l : (block (seed a s c) s.length c).length=east s.length c := List.length_ofFn
  by_cases b : i.toNat<east s.length c
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [block,List.getElem_ofFn,Option.getD_some,show (↑i.toNat:Int)=i by omega]
  rw [List.getElem?_eq_none (by omega),blank a s c i (by unfold east at b;omega)]
  rfl

theorem encoded (a : Bool) (s : List Record) {c : Nat} (h : c≤s.length) :
    machine.row (encode a s c)=seed a s c := by
  have tail (j : Nat) :
      Pulse.Deck.Cap.wall.read j=Cap.lower (seed a s c) (j+west s.length c) := by
    have pos := finish_site h
    have lo : bottom s.length c≤0 := by unfold bottom start lanes;omega
    rw [Cap.lower,show -1-↑(j+west s.length c:Nat)=
        bottom s.length c-1-↑(j+5*capTime s.length c:Nat) by unfold west;omega,
      western]
    change [true,false][j%2]'(by simp;omega)=decide (j%2=0)
    by_cases e : j%2=0
    · simp [e]
    simp [e,show j%2=1 by omega]
  rw [machine,Pulse.Deck.Cap.machine,encode,boxed _ _ _ tail]
  exact pack_block a s c

theorem complete (a : Bool) (s : List Record) {c : Nat} (h : c≤s.length) :
    let x := machine.row (encode a s c)
    ((∃ t, marker.fires (run x t)) ↔ c≤score a s) ∧
    (c≤score a s → marker.fires (run x (hitTime a s c)) ∧
      (∀ t<hitTime a s c, ¬marker.fires (run x t)) ∧
      hitTime a s c+240*score a s=3648*s.length+419+180*c) := by
  rw [encoded a s h]
  exact ⟨threshold a s h,fun u => ⟨(first_hit u).1,(first_hit u).2,hit_time a s c⟩⟩

end Rule30.Quick.Seven.Library.Braid.Pace
