import Rule30.PentaReedChain

/-! The count formula is for verification. Neither the clock update
nor its exhaustion predicate uses it. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass.Queue (Panel)
open Veil
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def count (p : CTS.Program) (w : Word) (k : Nat) := 2*k+(line p w k).length
def detects (p : CTS.Program) (q : Panel) (x : Row) := ∃i,empty (walk p q x i)=true

variable (p : CTS.Program) (q : Panel) (w : Word)
local notation "X" => Boot.board q w
local notation "M" => Veil.mask q w.length (Boot.seed q w)

theorem run_at (w0 : w≠[]) (k : Nat) (l : ∀i<k,line p w i≠[]) :
    walk p q X (count p w k)=token p w.length k M (line p w k) 0 ∧
    Grows p q X (count p w k) := by
  induction k with
  | zero =>
    rw [count,Nat.mul_zero,Nat.zero_add]
    change walk p q X w.length=token p w.length 0 M w 0 ∧ Grows p q X w.length
    rw [token,begin_at,enter p q w w0]
    exact ⟨rfl,start_order p q w⟩
  | succ k ih =>
    have r : ∀i<k,line p w i≠[] := fun _ u => l _ (by omega)
    obtain ⟨e,g⟩ := ih r
    obtain ⟨d,v,h⟩ := List.exists_cons_of_ne_nil (l k (by omega))
    have f := (certified p q w (Boot.known q w) k r).1
    rw [h] at e f
    have z := Veil.update p w k d v h
    have a : count p w (k+1)=count p w k+1+(issue p k d).length := by
      rw [count,count,z,h,List.length_cons,List.length_append];omega
    rw [a,z]
    exact command p q (List.length_pos_iff.mpr w0) d v _ f.1 f.head e g

theorem answer (w0 : w≠[]) (k : Nat) (l : ∀i<k,line p w i≠[]) :
    empty (walk p q X (count p w k))=true ↔ line p w k=[] := by
  have a := (certified p q w (Boot.known q w) k l).1.1
  rw [(run_at p q w w0 k l).1,token,final_iff p (List.length_pos_iff.mpr w0) a
    («M»:=M),and_iff_right rfl]

theorem reads (k : Nat) (h : line p w k≠[]) :
    cell p q X (walk p q X (count p w k))=(line p w k).head?.getD false := by
  have l := earlier_live p w k h
  have w0 : w≠[] := by cases k with
    | zero => exact h
    | succ k => exact l 0 (by omega)
  obtain ⟨d,v,z⟩ := List.exists_cons_of_ne_nil h
  have f := (certified p q w (Boot.known q w) k l).1
  rw [z] at f
  rw [(run_at p q w w0 k l).1,z]
  exact pop_cell p q (List.length_pos_iff.mpr w0) f.1 f.head

theorem result (w0 : w≠[]) :
    detects p q X ↔ ∃k,line p w k=[] := by
  constructor
  · rintro ⟨i,h⟩
    by_cases u : ∃k,line p w k=[]
    · exact u
    have l : ∀j<i,line p w j≠[] := fun j _ z => u ⟨j,z⟩
    have a : i≤count p w i := by unfold count;omega
    exact ⟨i,(answer p q w w0 i l).mp (by rw [hold _ _ _ i _ a h,h])⟩
  rintro ⟨k,h⟩
  induction k with
  | zero => exact False.elim (w0 h)
  | succ k ih =>
    by_cases u : line p w k=[]
    · exact ih u
    have l : ∀j<k+1,line p w j≠[] := by
      intro j a
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|b
      · exact u
      exact earlier_live p w k u j b
    exact ⟨_,(answer p q w w0 (k+1) l).mpr h⟩

end Rule30.Penta.Reed
