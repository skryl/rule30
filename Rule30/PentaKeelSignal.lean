import Rule30.PentaKeelIssue

/-! The single-ray rule detects genuine cyclic tag exhaustion.
The positive test concerns the externally computed date. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word line)
open Sail (panel ray)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

theorem event (k : Nat) (h : ∀i<k,line p w i≠[]) :
    alarm (walk p X (visit p w k))=true ↔ line p w k=[] := by
  rw [(sane ..).1,startAt p w k h]
  cases line p w k with
  | nil => simp [done,issued,cipher,service]
  | cons d v => simp [done,issued,cipher,service]

theorem before (k : Nat) (h : line p w k≠[]) :
    alarm (walk p X (visit p w k))=false := by
  rw [Bool.eq_false_iff,Ne,event p w k (Veil.earlier_live _ _ _ h)]
  exact h

theorem first (k : Nat) (h : line p w (k+1)=[]) (l : line p w k≠[]) :
    let n := ready w.length+2*(k+1)-w.length
    alarm (walk p X n)=true ∧ ∀i<n,alarm (walk p X i)=false := by
  have b : ∀i<k+1,line p w i≠[] := by
    intro i u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|f
    · exact l
    exact Veil.earlier_live p w k l i f
  have d := (event p w (k+1) b).mpr h
  rw [visit,h,List.length_nil,Nat.add_zero] at d
  obtain ⟨v,z,e⟩ := List.exists_cons_of_ne_nil l
  have c := Veil.update p w k v z e
  rw [h,eq_comm,List.append_eq_nil_iff] at c
  rw [c.1] at e
  have g := before p w k l
  rw [visit,e,List.length_cons,List.length_nil] at g
  refine ⟨d,fun i r => quiet p X (by omega) g⟩

theorem always (h : ∀k,line p w k≠[]) (i : Nat) :
    alarm (walk p X i)=false := by
  have b : i≤visit p w (i+w.length) := by rw [visit];omega
  exact quiet p X b (before p w _ (h _))

theorem source : detects p X ↔ ∃k,line p w k=[] := by
  constructor
  · rintro ⟨i,h⟩
    by_cases l : ∃k,line p w k=[]
    · exact l
    rw [always p w (fun k z => l ⟨k,z⟩)] at h
    contradiction
  rintro ⟨k,h⟩
  induction k with
  | zero => exact ⟨_,(event p w _ (by omega)).mpr h⟩
  | succ k ih =>
    by_cases u : line p w k=[]
    · exact ih u
    exact ⟨_,(first p w k h u).1⟩

def Held (m : Nat) (c : Job) :=
  ∃ v k n,c=service (station m) (rank m) v k n

theorem remains (i : Nat) :
    Held w.length (state p X (ready w.length+i)) := by
  induction i with
  | zero => exact ⟨_,_,_,launch p w⟩
  | succ i ih =>
    rw [←Nat.add_assoc]
    cases h : alarm (walk p X (ready w.length+i))
    · have d := (sane p X (ready w.length+i)).1.symm.trans h
      rw [next p X rfl d]
      obtain ⟨v,k,n,e⟩ := ih
      rw [e]
      cases n <;> exact ⟨_,_,_,rfl⟩
    · unfold state
      rw [stopped p X h]
      exact ih

theorem oneRay (i : Nat) (l : ready w.length≤i) :
    site (walk p X i)=panel.tap (rank w.length)+↑(32*walk p X i) := by
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨v,k,n,h⟩ := remains p w b
  rw [←e] at h
  unfold state at h
  rw [site,h,←where_at];rfl

end Rule30.Penta.Keel
