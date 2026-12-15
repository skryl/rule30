import Rule30.QuickLibraryPaceAlarm
import Rule30.QuickLibraryBraidStop

/-!
A finite patch between alternating and blank half-lines. The same
detector and backgrounds work at every threshold and every length.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Watched (pack pack_bit)
open Packet (Has)
set_option exponentiation.threshold 300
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

theorem raw_record {x : Row} {j : Int} {d : Record} {u v : List Record}
    (h : Bed x j 0 (body (u++d::v))) :
    Has x (j-1264*↑u.length-274) 274 (initial d) := by
  induction u generalizing j with
  | nil =>
    rw [List.nil_append,body] at h
    rw [show j-1264*↑([] : List Record).length-274=j-274 by simp,←first d]
    exact h.head
  | cons a u ih =>
    rw [List.cons_append,body] at h
    have m : Bed x (j-274-198-198-198-198-198) 0 (body (u++d::v)) :=
      h.tail.tail.tail.tail.tail.tail
    rw [List.length_cons,show j-1264*↑(u.length+1:Nat)-274=
      j-274-198-198-198-198-198-1264*↑u.length-274 by omega]
    exact ih m

theorem literal (a : Bool) (u v : List Record) (d : Record) {c : Nat}
    (h : c≤(u++d::v).length) :
    let x := machine.row (encode a (u++d::v) c)
    let j := top (u++d::v).length c
    x (j+20)=a ∧ x (j-1264*↑u.length-79)=d.1 ∧ x (j-1264*↑u.length-11)=d.2 := by
  rw [encoded a _ h]
  have loaded := program a (u++d::v) c
  have e := loaded.header 20 (by decide)
  have left := raw_record (u:=u) (v:=v) (d:=d) loaded.data 195 (by decide)
  have right := raw_record (u:=u) (v:=v) (d:=d) loaded.data 263 (by decide)
  rw [launch_bits,if_pos rfl] at e
  rw [initial_bits,if_pos rfl] at left
  rw [initial_bits,if_neg (by decide),if_pos rfl] at right
  simp only
  refine ⟨e.symm,?_,?_⟩
  · rw [left]
    congr 1
    omega
  rw [right]
  congr 1
  omega

theorem complete (a : Bool) (s : List Record) {c : Nat} (h : c≤s.length) :
    let x := machine.row (encode a s c)
    ((∃ t, marker.fires (run x t)) ↔ c≤score a s) ∧
    (c≤score a s → marker.fires (run x (hitTime a s c)) ∧
      (∀ t<hitTime a s c, ¬marker.fires (run x t)) ∧
      hitTime a s c+240*score a s=3648*s.length+419+180*c) := by
  rw [encoded a s h]
  exact ⟨threshold a s h,fun u => ⟨(first_hit u).1,(first_hit u).2,hit_time a s c⟩⟩

end Rule30.Quick.Seven.Library.Braid.Pace
