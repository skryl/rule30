import Rule30.SuccinctWestCubeRead

/-! The untouched wave is the only rejecting assignment. Every other
assignment first fires the same five-site detector. Everything west
of the packet is free up to and including that decision. -/
namespace Rule30.Succinct.West.Wave.Cube
open Transport
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local irreducible] Rule30.run

def put (k : Nat) (u v e : Bool) (x : Row) : Row := fun i =>
  if left k≤i ∧ i<left k+16 then stock i ^^ change u v e (i-left k).toNat else x i

def board (k : Nat) (u v e : Bool) := put k u v e stock

theorem idle (k : Nat) : board k true true true=stock := by
  funext i
  have a (j : Nat) : change true true true j=false := by
    unfold change
    repeat' first | rfl | split
  rw [board,put,a,Bool.xor_false,ite_self]

theorem set (k : Nat) (u v e : Bool) {x : Row}
    (b : ∀i : Int,left k+16≤i → x i=stock i) :
    Ready (put k u v e x) k u v e := by
  constructor
  · intro i l
    rw [put,if_pos (by omega),align,literals u v e ⟨i,l⟩,
      show (left k+↑i-left k).toNat=i by omega]
  intro i
  rw [put,if_neg (by omega),b _ (by omega),Int.add_assoc,align,supply,pattern,pattern,
    show (12:Int)+(↑(16:Nat)+↑i)=3+↑(25:Nat)+↑i by omega]

theorem launch (k : Nat) (u v e : Bool) : Ready (board k u v e) k u v e :=
  set k u v e (fun _ _ => rfl)

def First (x : Row) (t : Nat) :=
  (∀s,s<t → ¬alarm.fires (run x s)) ∧ alarm.fires (run x t)

theorem first {k : Nat} {u v e : Bool} {x : Row}
    (h : Ready x k u v e) (a : (u && v && e)=false) :
    First x (date k) := ⟨quiet h,(receive h).2.mpr a⟩

theorem nand (k : Nat) (u v e : Bool) :
    (alarm.eventually (board k u v e) ↔ (u && v && e)=false) ∧
    ((u && v && e)=false → First (board k u v e) (date k)) := by
  have h := first (launch k u v e)
  refine ⟨⟨?_,fun a => ⟨date k,(h a).2⟩⟩,h⟩
  rintro ⟨t,f⟩
  cases u <;> cases v <;> cases e <;> try rfl
  rw [idle] at f
  exact False.elim (Dock.dark 77 t f)

end Rule30.Succinct.West.Wave.Cube
