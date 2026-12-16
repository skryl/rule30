import Rule30.CyclicScanHornSirenBlocks

/-! The schedule distinguishes five pairs of possible writes. It depends on p and the source cursor alone. Which member actually writes is a live bit. -/
namespace Rule30.CyclicScan.HornSiren
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

inductive Key where | one | both | low | badge | second
  deriving DecidableEq, Inhabited, Repr

open Key

def out : Key → Bool → Tape
  | one,true => [hi]
  | both,_ => [lo,hi]
  | badge,true => [none]
  | second,false => [lo,hi]
  | _,_ => []

def on (q : Key) (b : Bool) := !(out q b).isEmpty

def post : Nat → Key
  | 0 => badge
  | 1 => second
  | 2 => one
  | 3 => second
  | 4 => badge
  | k+5 => if k%2=0 then second else low

def primary (p j : Nat) : Key :=
  if j=0 then one else if j=1 then both else if j<date p then low
  else post (j-date p)

def doubledAt (p j : Nat) : Bool := decide (j=date p+3 ∨ date p+5≤j)

def task (p j d : Nat) : Key :=
  if d=0 then primary p j
  else if (d=1 ∨ d=2) ∧ doubledAt p j then badge else low

def key (p k : Nat) := task p (k/4) (k%4)

def displays (p : Nat) (b : Bool) (j : Nat) (a : Cell) :=
  a=(if b && doubledAt p j then none else some (on (primary p j) b)) ∧
  (match a with
   | none => []
   | some c => write original j (some c))=out (primary p j) b

theorem advanced (p : Nat) (b : Bool) (k : Nat) :
    ∃a u, rest b k=a::u ∧ displays p b (date p+k) a := by
  have h : primary p (date p+k)=post k := by
    unfold primary date
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  cases b
  · have s : post k=second ↔ k%2=1 := by
      match k with
      | 0 | 1 | 2 | 3 | 4 => decide
      | k+5 =>
        rw [post]
        split
        · exact iff_of_true rfl (by omega)
        exact iff_of_false (by decide) (by omega)
    by_cases e : k%2=1
    · refine ⟨hi,[],by simp [rest,show k%2≠0 by omega],?_⟩
      rw [displays,h,s.mpr e]
      exact ⟨rfl,otherSlot _ (by unfold date;omega)⟩
    refine ⟨lo,[hi],by simp [rest,show k%2=0 by omega],?_⟩
    rw [displays,h]
    have u : post k=one ∨ post k=badge ∨ post k=low := by
      match k with
      | 0 | 2 | 4 => decide
      | 1 | 3 => omega
      | k+5 => simp [post,show k%2≠0 by omega]
    rcases u with u|u|u <;> rw [u] <;> exact ⟨rfl,rfl⟩
  match k with
  | 0 =>
    refine ⟨hi,[lo,hi],rfl,?_⟩
    rw [displays,h,doubledAt,decide_eq_false (by omega)]
    exact ⟨rfl,markedSlot _ (by unfold date;omega)⟩
  | 1 =>
    refine ⟨lo,[hi,none],rfl,?_⟩
    rw [displays,h,doubledAt,decide_eq_false (by omega)]
    exact ⟨rfl,rfl⟩
  | 2 =>
    refine ⟨hi,[none],rfl,?_⟩
    rw [displays,h,doubledAt,decide_eq_false (by omega)]
    exact ⟨rfl,mainSlot _ (by unfold date;omega)⟩
  | 3 =>
    refine ⟨none,[hi],rfl,?_⟩
    rw [displays,h,doubledAt,decide_eq_true (by omega)]
    exact ⟨rfl,rfl⟩
  | 4 =>
    refine ⟨hi,[none,none],rfl,?_⟩
    rw [displays,h,doubledAt,decide_eq_false (by omega)]
    exact ⟨rfl,markedSlot _ (by unfold date;omega)⟩
  | k+5 =>
    refine ⟨none,train (k+2),more _,?_⟩
    rw [displays,h,doubledAt,decide_eq_true (by omega),post]
    by_cases e : k%2=0
    · rw [if_pos e];exact ⟨rfl,rfl⟩
    rw [if_neg e];exact ⟨rfl,rfl⟩

theorem follows (p : Nat) (b : Bool) (j : Nat) :
    ∃a u,orbit p b (4*j)=packet original j (a::u) ∧ displays p b j a := by
  by_cases z : j=0
  · subst j
    refine ⟨_,_,startAt p b,?_⟩
    rw [displays,primary,if_pos rfl,doubledAt,decide_eq_false (by omega)]
    cases b <;> exact ⟨rfl,rfl⟩
  by_cases o : j=1
  · subst j
    refine ⟨_,_,firstAt p b,?_⟩
    rw [displays,primary,if_neg (by decide : ¬(1:Nat)=0),if_pos rfl,doubledAt,decide_eq_false (by omega)]
    cases b <;> exact ⟨rfl,rfl⟩
  by_cases l : j<date p
  · have q := waiting p b (j-2) (by unfold date at l;omega)
    rw [show 2+(j-2)=j by omega,
        show 4*p-(j-2)=4*p-(j-2)-1+1 by unfold date at l;omega,
        older,List.replicate_succ,List.cons_append] at q
    refine ⟨lo,_,q,?_⟩
    rw [displays,primary,if_neg z,if_neg o,if_pos l,doubledAt,decide_eq_false (by omega)]
    cases b <;> exact ⟨rfl,rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  obtain ⟨a,u,e,h⟩ := advanced p b k
  exact ⟨a,u,by rw [later,e],h⟩

end Rule30.CyclicScan.HornSiren
