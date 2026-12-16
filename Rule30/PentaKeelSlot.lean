import Rule30.PentaKeelSignal

/-! Ordered physical samples for each written position. The first bit
is the mask used by the external update. The second bit is the actual
symbol returned at its later pop. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

theorem reads (k : Nat) (h : line p w k≠[]) :
    sample p X (visit p w k)=(line p w k).head?.getD false := by
  have a := startAt p w k (Veil.earlier_live _ _ _ h)
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil h
  rw [e] at a ⊢
  exact current w p a

theorem writes (k : Nat) (d : Bool) (v : Word) (h : line p w k=d::v)
    (i : Nat) (l : i<(Veil.issue p k d).length) :
    sample p X (visit p w k+1+i)=key w (k+(d::v).length+i) := by
  have a := startAt p w k (Veil.earlier_live _ _ _ (by simp [h]))
  rw [h] at a
  have u := issuedAt p w a i (Nat.le_of_lt l)
  dsimp only at u
  rw [show (Veil.issue p k d).length-i=(Veil.issue p k d).length-(i+1)+1 by omega] at u
  rw [fresh w p u,List.length_append,List.length_take,Nat.min_eq_left (Nat.le_of_lt l),
    List.length_cons,show k+1+(v.length+i)=k+(v.length+1)+i by omega]

theorem laterVisit {i n : Nat} (l : i<n) (a : alarm (walk p X n)=false) :
    walk p X i<walk p X n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have q := quiet p X (Nat.le_succ n) a
    have b : walk p X n<walk p X (n+1) := (causal p _ _ q).1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
    · exact b
    exact Nat.lt_trans (ih e q) b

theorem returnBit (k : Nat) (d : Bool) (v : Word) (h : line p w k=d::v)
    (i : Nat) (l : i<(Veil.issue p k d).length) :
    let j := k+(d::v).length+i
    let a := visit p w k+1+i
    let b := visit p w j
    sample p X a=key w j ∧ sample p X b=(Veil.issue p k d)[i] ∧
    walk p X a < walk p X b ∧
    site (walk p X a)-↑(32*walk p X a)=site (walk p X b)-↑(32*walk p X b) := by
  let j := k+(d::v).length+i
  have c : (line p w j).head?=some (Veil.issue p k d)[i] := Veil.back p w k d v h i l
  have g : line p w j≠[] := by intro b;rw [b] at c;contradiction
  have u := growth p w k (by simp [h])
  rw [h,List.length_cons] at u
  have b : ready w.length≤visit p w k := by rw [visit,h,List.length_cons];omega
  have o : visit p w k+1+i<visit p w j := by
    have a := List.length_pos_iff.mpr g
    have e : j=k+(v.length+1)+i := rfl
    rw [visit,visit,h,List.length_cons];omega
  have z := reads p w j g
  rw [c] at z
  refine ⟨writes p w _ _ _ h i l,z,laterVisit p w o (before p w j g),?_⟩
  have a := oneRay p w (visit p w k+1+i) (by omega)
  have d' := oneRay p w (visit p w j) (by omega)
  rw [a,d',Int.add_sub_cancel,Int.add_sub_cancel]

end Rule30.Penta.Keel
