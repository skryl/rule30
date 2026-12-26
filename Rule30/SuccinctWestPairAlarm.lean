import Rule30.SuccinctWestPairRead

/-! A two-cell change at a binary address suffices. A fixed detector
at zero gives an all-time NAND test. With inputs 11 the entire row
is the undisturbed wave. -/
namespace Rule30.Succinct.West.Wave.Pair
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] Rule30.run

def put (k : Nat) (u v : Bool) (x : Row) : Row := fun i =>
  if i=left k+9 then u else if i=left k+10 then v else x i

def board (k : Nat) (u v : Bool) := put k u v stock

theorem idle (k : Nat) : board k true true=stock := by
  have a : stock (left k+9)=true := by rw [align];rfl
  have b : stock (left k+10)=true := by rw [align];rfl
  funext i
  unfold board put
  split
  · subst i;exact a.symm
  split
  · subst i;exact b.symm
  rfl

theorem set (k : Nat) (u v : Bool) {x : Row}
    (e : ∀i : Int,left k≤i → x i=stock i) :
    View (put k u v x) (left k) (seed u v) := by
  constructor
  · intro i l
    rw [put,e _ (by omega),align,pins u v ⟨i,l⟩]
    dsimp
    repeat' first | rfl | omega | split
  intro i
  rw [put,if_neg (by omega),if_neg (by omega),e _ (by omega),Int.add_assoc,
    align,supply,pattern,pattern,show (15:Int)+(11+↑i)=26+↑i by omega]

theorem launch (k : Nat) (u v : Bool) : View (board k u v) (left k) (seed u v) :=
  set k u v (fun _ _ => rfl)

def First (x : Row) (t : Nat) :=
  (∀s,s<t → ¬alarm.fires (run x s)) ∧ alarm.fires (run x t)

theorem first {k : Nat} {u v : Bool} {x : Row}
    (h : View x (left k) (seed u v)) (e : (u && v)=false) :
    First x (date k) := ⟨quiet h,(receive h).2.mpr e⟩

theorem nand (k : Nat) (u v : Bool) :
    (alarm.eventually (board k u v) ↔ (u && v)=false) ∧
    ((u && v)=false → First (board k u v) (date k)) := by
  have h := first (launch k u v)
  refine ⟨⟨?_,fun e => ⟨date k,(h e).2⟩⟩,h⟩
  rintro ⟨t,f⟩
  cases u <;> cases v <;> try rfl
  rw [idle] at f
  exact False.elim (Dock.dark 260 t f)

end Rule30.Succinct.West.Wave.Pair
