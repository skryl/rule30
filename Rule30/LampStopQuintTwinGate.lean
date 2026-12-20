import Rule30.LampStopQuintTwinTables

/-!
One 70-tick Boolean operation with two independent inputs, an
editable generated command and a canonical register output. The
preparation for a given truth table is common to all four input
choices except for the two named sites.
-/
namespace Rule30.LampStop.Quint.Twin
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1800000

def encode (g : Bool → Bool → Bool) : Table :=
  ⟨(g false false).toNat+2*(g false true).toNat+4*(g true false).toNat+8*(g true true).toNat,
    by cases g false false <;> cases g false true <;> cases g true false <;>
      cases g true true <;> decide⟩

theorem all (g : Bool → Bool → Bool) (b o : Bool) : output (encode g) b o=g b o := by
  have e : ∀p q r s b o : Bool,output (encode (four p r q s)) b o=four p r q s b o :=
    by decide +kernel
  have h : g=four (g false false) (g true false) (g false true) (g true true) := by
    funext u v
    cases u <;> cases v <;> rfl
  rw [h,e]

def decode (j : Int) (t : Table) (b o : Bool) (y : Row) :=
  plant j (initial (state b o))
    (plant (j-4) (alpha t b o) (plant (j-8) (beta t b o)
      (face (j-12) (branch (output t b o)) y)))

def install (j : Int) (t : Table) (o : Bool) (y : Row) :=
  stock j o (decode (j-16) t false false y)

def board (j : Int) (t : Table) (b o : Bool) (y : Row) :=
  face j (branch b) (install j t o y)

variable {j : Int} {t : Table} {x y : Row} {b o : Bool}

theorem common (j : Int) (t : Table) (b o : Bool) (y : Row) (i : Int) (l : i<j-13) :
    decode j t false false y i=decode j t b o y i := by
  unfold decode
  apply entry_link t b o j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl)) _ _ l
  rw [show j-8=j-4-4 by omega]
  apply alpha_link t b o (j-4) _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
  rw [show j-12=j-4-4-4 by omega]
  apply beta_link t b o (j-4-4) _ _ (face_sites _ _ _) (face_sites _ _ _)
  intro k r
  rw [face,face,if_pos r,if_pos r]

theorem post (h : Fits x j (face j (state b o) (decode j t false false y))) :
    Fits (run x 30) (j-12) (face (j-12) (branch (output t b o)) y) := by
  have z : Fits x j (decode j t b o y) := by
    intro i l
    rw [h _ l,face]
    split
    · rename_i e
      exact common _ _ _ _ _ _ e
    · rename_i e
      rw [decode,plant,if_neg e,if_pos l]
  rw [decode] at z
  have f := step (step z (valid _)) (alpha_valid _ _ _)
  rw [show j-4-4=j-8 by omega] at f
  have r := step f (beta_valid _ _ _)
  rw [←run_add,←run_add,show j-8-4=j-12 by omega] at r
  exact r

theorem gate (h : Fits x j (board j t b o y)) :
    run x 20 (j-13)=(b ^^ o) ∧
    Fits (run x 70) (j-28) (face (j-28) (branch (output t b o)) y) ∧
    ∀e,Fits (run (edited x j e) 50) (j-28)
      (face (j-28) (branch (output t b (b ^^ e))) y) := by
  change Fits x j (mount j b o (decode (j-16) t false false y)) at h
  have z := execute h
  rw [show 70=40+30 by decide,run_add,←show j-16-12=j-28 by omega]
  refine ⟨z.1,post z.2.1,fun e => ?_⟩
  rw [show 50=20+30 by decide,run_add]
  exact post (z.2.2 e)

theorem independent (h : Fits x j (board j t b o y)) (r e : Bool) :
    x (j-4)=b ∧ x (j-14)=o ∧
    Fits (put (put x (j-14) e) (j-4) r) j (board j t r e y) := by
  change Fits x j (mount j b o (decode (j-16) t false false y)) at h
  have z := inputs h
  refine ⟨z.1,z.2,fun i l => ?_⟩
  change _=mount j r e (decode (j-16) t false false y) i
  rw [←write j b o r e,put,put,put,put,h _ l]

end Rule30.LampStop.Quint.Twin
