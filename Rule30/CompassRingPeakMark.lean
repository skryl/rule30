import Rule30.CompassRingPeakLetter

/-!
A single colour pair per marked slot sees every marked event while
the source consumes its original input, for all three-entry tables.
The comparison is meaningful even when earlier appendants are nonempty.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open HeadPilot (q live)
open Pulse (Word)
open CTS (next initial Config)
open Plan (Target)

def pulse (i : Nat) (x : Row) (t u : Nat) :=
  Link x t u ∧ hue x t=label i (some true) ∧
    hue x u=(label i (some true)+scale (i%3))%13

theorem colors (i : Nat) :
    label i (some true)<13 ∧ usable (scale (i%3)%13) := by
  have a : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rw [label]
  unfold usable
  rcases a with h|h|h <;> rw [h] <;> decide

theorem distinct (i j : Nat) :
    label i (some true)=label j (some true) ↔ i%3=j%3 := by
  have a : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  have b : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rw [label,label]
  rcases a with h|h|h <;> rcases b with g|g|g <;> rw [h,g] <;> decide

theorem pulse_iff (i : Nat) (w : Word) (t u : Nat) :
    pulse i (code.row w) t u ↔ ∃ j<w.length,
      t=whenAt w j ∧ u=announce w j ∧ j%3=i%3 ∧ (w.drop j).head?=some true := by
  constructor
  · rintro ⟨a,g,h⟩
    have d : jump (code.row w) t u=scale (i%3)%13 := by
      have := (colors i).1
      rw [jump,g,h]
      omega
    have e : emit (code.row w) t u=some (some true) := by
      rw [emit,d,if_pos (colors i).2,g,table]
    obtain ⟨j,lo,rfl,rfl,b⟩ := (content a).mp e
    rw [seen,if_pos lo,b,distinct] at g
    have hi : j<w.length := by
      apply Nat.lt_of_not_ge
      intro z
      rw [List.drop_eq_nil_of_le z] at b
      contradiction
    exact ⟨j,hi,rfl,rfl,g,b⟩
  rintro ⟨j,lt,rfl,rfl,z,b⟩
  have a : hue (code.row w) (whenAt w j)=label i (some true) := by
    rw [seen,if_pos (Nat.le_of_lt lt),b,distinct]
    exact z
  refine ⟨pair ..,a,?_⟩
  rw [encoded,row,color] at a
  rw [encoded,row,color,announce,←Nat.add_assoc,Nat.add_mod,rotating,z,a,Nat.add_mod_mod]

theorem points (p : Target) (s : p.prog.size=3) (q : p.Phase) (w v : Word)
    {j : Nat} (a : j<w.length) :
    p.marked (iterateSource next (Config.mk q (w++v)) j) ↔
      (q.val+j)%3=p.mark.val ∧ (w.drop j).head?=some true := by
  induction j generalizing q w v with
  | zero =>
    cases w with
    | nil => simp at a
    | cons b w =>
      have h := q.isLt
      rw [Nat.add_zero,Nat.mod_eq_of_lt (by omega : q.val<3)]
      simp [iterateSource,Plan.Target.marked,Fin.ext_iff]
  | succ j ih =>
    cases w with
    | nil => simp at a
    | cons b w =>
      have e : next (p:=p.prog) ⟨q,(b::w)++v⟩=⟨p.inc q,w++(v++p.emit q b)⟩ := by
        cases b <;> simp [next,Plan.Target.inc,Plan.Target.emit]
      rw [iterateSource,e,ih _ _ _ (by simp at a;omega),Plan.Target.inc]
      simp only [List.drop_succ_cons,s]
      rw [Nat.mod_add_mod,show q.val+1+j=q.val+(j+1) by omega]

theorem direct (p : Target) (s : p.prog.size=3) (w : Word) (t u : Nat) :
    pulse p.mark.val (code.row w) t u ↔ ∃ j<w.length,
      t=whenAt w j ∧ u=announce w j ∧ p.marked (iterateSource next (initial p.prog w) j) := by
  rw [pulse_iff,Nat.mod_eq_of_lt (by have := p.mark.isLt;omega : p.mark.val<3)]
  apply exists_congr
  intro j
  apply and_congr_right
  intro h
  have b := points p s ⟨0,p.prog.positive⟩ w [] h
  simp only [List.append_nil,Nat.zero_add] at b
  rw [initial,b]

theorem firstPass (p : Target) (s : p.prog.size=3) (w : Word) :
    (∃ t u, pulse p.mark.val (code.row w) t u) ↔ p.during (initial p.prog w) w.length := by
  simp only [direct p s]
  constructor
  · rintro ⟨_,_,j,h,_,_,b⟩
    exact ⟨j,h,b⟩
  rintro ⟨j,h,b⟩
  exact ⟨_,_,j,h,rfl,rfl,b⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
