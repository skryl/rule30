import Rule30.BobbinRelayPages

/-!
The two consecutive branch checks restore the selector with the
correct polarity for the next pair. They guarantee a mark on either
page as soon as a decision has been made. A later positive mark can
never precede the check of some true running total.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Ivy.Fifo (Word)
open Quad.Command.BobbinStation.Bank
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def markAt (r : Bool) (k : Nat) := if r then one k else one k+1
def stamp (r : Bool) (k : Nat) := 5525+anchor (markAt r k)
def Report (s : Program) (r : Bool) (t : Nat) :=
  ∃i,i≤(tables s).length ∧ t=5525+anchor i ∧ register s r i=4
def answer (s : Program) (r : Bool) :=
  Array.Source.answer (column s r) (select r s.a) (select r s.b)

variable {s : Program} {k i t : Nat} {r : Bool}

theorem quietStage (r v : Bool) : triple r true v≠4 := by
  cases r <;> cases v <;> decide

theorem positive (r z : Bool) : store r z=4 ↔ r=true ∧ z=true := by
  cases r <;> cases z <;> decide

theorem prior (r z v : Bool) : triple r (!z) (!v)=4 → z=true := by
  cases r <;> cases z <;> cases v <;> decide

theorem readout (l : k≤s.data.length) (r : Bool) :
    register s r (markAt r k)=4 ↔ total s r k=true := by
  obtain ⟨a,b⟩ := heads s r l
  cases r
  · rw [markAt,if_neg (by decide),b,positive];simp
  rw [markAt,if_pos rfl,a,positive];simp

theorem marked (l : k≤s.data.length) (h : total s r k=true) :
    Report s r (stamp r k) := by
  exact ⟨markAt r k,by rw [length];unfold markAt one;split <;> omega,
    rfl,(readout l r).mpr h⟩

theorem explains (h : Report s r t) : ∃k,k≤s.data.length ∧ total s r k=true ∧ stamp r k≤t := by
  obtain ⟨n,l,e,v⟩ := h
  have a : 2≤n := by
    apply Decidable.byContradiction;intro b
    rcases (show n=0 ∨ n=1 by omega) with u|u
    · rw [u] at v
      change code r=4 at v
      cases r <;> contradiction
    rw [u,argument] at v
    exact quietStage _ _ v
  by_cases f : n=(tables s).length
  · rw [f,terminal] at v
    split at v
    next d =>
      refine ⟨s.data.length,Nat.le_refl _,d,?_⟩
      rw [length] at f
      unfold stamp markAt one anchor period
      unfold anchor period at e
      split <;> omega
    contradiction
  rw [length] at f l
  let k := (n-2)/4
  have u : k≤s.data.length := by unfold k;omega
  obtain ⟨y,z⟩ := heads s r u
  rcases (show n=one k ∨ n=one k+1 ∨
      (k<s.data.length ∧ (n=one k+2 ∨ n=one k+3)) by unfold one k;omega)
    with b|b|⟨g,b⟩
  · rw [b,y,positive] at v
    exact ⟨k,u,v.2,by rw [stamp,markAt,if_pos v.1,e,b];omega⟩
  · rw [b,z,positive] at v
    have c : r≠true := by intro m;simp [m] at v
    exact ⟨k,u,v.2,by rw [stamp,markAt,if_neg c,e,b];omega⟩
  obtain ⟨y',z'⟩ := data s r g
  rcases b with b|b
  · rw [b,y'] at v
    refine ⟨k,u,prior _ _ _ v,?_⟩
    unfold stamp markAt anchor period
    unfold anchor period at e
    split <;> omega
  rw [b,z'] at v
  exact False.elim (quietStage _ _ v)

theorem endValue (s : Program) (r : Bool) : total s r s.data.length=answer s r := by
  rw [total,Finite.total,←width s r,List.take_length]
  rfl

theorem fires (s : Program) (r : Bool) : (∃ t,Report s r t) ↔ answer s r=true := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨k,_,v,_⟩ := explains h
    rw [total,Finite.total,Bool.or_eq_true,List.contains_iff_mem] at v
    rw [answer,Array.Source.answer,Bool.or_eq_true,List.contains_iff_mem]
    exact v.imp_right List.mem_of_mem_take
  intro h
  exact ⟨_,marked (Nat.le_refl _) ((endValue s r).trans h)⟩

theorem first (l : k≤s.data.length) (h : total s r k=true)
    (u : ∀j<k,total s r j=false) :
    Report s r (stamp r k) ∧ ∀ t<stamp r k,¬Report s r t := by
  refine ⟨marked l h,?_⟩
  intro t m z
  obtain ⟨i,_,v,e⟩ := explains z
  have b : i<k := by
    unfold stamp markAt one anchor period at e m
    split at e <;> split at m <;> omega
  rw [u _ b] at v
  contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Pages
