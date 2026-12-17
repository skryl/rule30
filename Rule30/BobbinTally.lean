import Rule30.BobbinTritResult

/-! Replacing any finite set of distinct fourth cells in a generated
phase-four page. These are ordinary tape edits. Each site controls
an actual append of X. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


abbrev Index := List Nat

def total : Word → Nat
  | [] => 0
  | a::as => a.toNat+total as

def follow (P : Nat → Bool → Prop) : Index → Word → Prop
  | [], [] => True
  | i::is, a::as => P i a ∧ follow P is as
  | _, _ => False

def marked (u : Word) := follow (fun i a => u[i]?=some a)
def clean : Index → Prop
  | [] => True
  | i::is => (∃k,i=5*k+3) ∧ i∉is ∧ clean is

def patch (u : Word) : Index → Word → Word
  | i::is, a::as => patch (u.set i a) is as
  | _,_ => u

variable {u v a b : Word} {p : Index} {i : Nat} {x : Bool}

theorem bound (a : Word) : total a≤a.length := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    rw [total,List.length_cons]
    cases x <;> simp <;> omega

theorem combine (u v : Word) : total (u++v)=total u+total v := by
  induction u with
  | nil => rw [List.nil_append,total,Nat.zero_add]
  | cons x u ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

theorem take {P Q : Nat → Bool → Prop} (g : follow P p a)
    (h : ∀i∈p,∀x,P i x → Q i x) : follow Q p a := by
  induction p generalizing a with
  | nil => cases a <;> exact g
  | cons i p ih =>
    cases a with
    | nil => contradiction
    | cons x a =>
      exact ⟨h i (by simp) _ g.1,ih g.2 (fun k m => h k (List.mem_cons_of_mem _ m))⟩

theorem wider (g : marked u p a) (v : Word) : marked (u++v) p a := by
  refine take g ?_
  intro i _ x h
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h

theorem keep (g : marked u p a) (h : i∉p) (x : Bool) : marked (u.set i x) p a := by
  refine take g ?_
  intro j m _ z
  exact (List.getElem?_set_ne (show i≠j by rintro rfl;contradiction)).trans z

theorem member (e : clean p) (m : i∈p) : ∃k,i=5*k+3 := by
  induction p with
  | nil => contradiction
  | cons j p ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact e.1
    exact ih e.2.2 h

theorem present (g : marked u p a) (h : i∈p) : i<u.length := by
  induction p generalizing a with
  | nil => contradiction
  | cons j p ih =>
    cases a with
    | nil => contradiction
    | cons x a =>
      rcases List.mem_cons.mp h with rfl|m
      · exact (List.getElem?_eq_some_iff.mp g.1).choose
      exact ih g.2 m

theorem same (u b : Word) (p : Index) : (patch u p b).length=u.length := by
  induction p generalizing u b with
  | nil => cases b <;> rfl
  | cons j p ih =>
    cases b with
    | nil => rfl
    | cons x b => rw [patch,ih,List.length_set]

theorem untouched (h : i∉p) : (patch u p b)[i]?=u[i]? := by
  induction p generalizing u b with
  | nil => cases b <;> rfl
  | cons j p ih =>
    cases b with
    | nil => rfl
    | cons x b =>
      rw [patch,ih (fun m => h (List.mem_cons_of_mem _ m)),List.getElem?_set_ne
        (show j≠i by rintro rfl;exact h (by simp))]

theorem before (g : marked u p a) (v b : Word) : patch (u++v) p b=patch u p b++v := by
  have h : ∀i∈p,i<u.length := fun _ m => present g m
  clear g
  induction p generalizing u b with
  | nil => cases b <;> rfl
  | cons i p ih =>
    cases b with
    | nil => rfl
    | cons x b =>
      rw [patch,patch,List.set_append_left _ _ (h _ (by simp))]
      exact ih _ (by simpa using (fun k m => h k (List.mem_cons_of_mem i m) : ∀k∈p,k<u.length))

theorem changed (e : clean p) (g : marked u p a) (l : b.length=a.length) :
    marked (patch u p b) p b := by
  induction p generalizing u a b with
  | nil =>
    cases a with
    | nil => cases b <;> simp_all [marked,follow]
    | cons => contradiction
  | cons i p ih =>
    cases a with
    | nil => contradiction
    | cons y a =>
      cases b with
      | nil => contradiction
      | cons x b =>
        rw [patch]
        exact ⟨(untouched e.2.1).trans (List.getElem?_set_self
          (List.getElem?_eq_some_iff.mp g.1).choose),
          ih e.2.2 (keep g.2 e.2.1 _) (Nat.succ.inj l)⟩


end Rule30.ForwardLoom.Bobbin.Trit.Tally
