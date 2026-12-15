import Rule30.ForwardLoomSeamRun

/-! Traverse any nonreporting prefix. The unbounded count n is
the number of completed 01 packets. The physical phase bit records
the parity of this count plus the compulsory 00 packets. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

inductive Prefix : Word → Bool → Nat → Prop
  | empty : Prefix [] false 0
  | snoc {u q n b} (h : Prefix u q n) (e : hit q b=false) :
      Prefix (u++[b]) (turn q b) (n+b.toNat)

def readTime (u : Word) := 20*u.length+4
def age (w u : Word) (n : Nat) := steps w+2*(u.length+n)
def arg (v : Word) := v.head?.getD true
def stay (v : Word) := match v with
  | [] => []
  | _::w => script w

theorem behind (v : Word) : restBits v=frame (arg v)++stay v := by
  cases v <;> rfl

theorem ahead (v : Word) : tape (stay v) 0=false := by
  cases v with
  | nil => exact empty
  | cons _ w => exact sensor w

variable {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
include h

theorem Prefix.parity : q=decide ((u.length+n)%2=1) := by
  induction h with
  | empty => rfl
  | @snoc u q n b h e ih =>
    rw [turn,List.length_append,List.length_singleton]
    cases b <;> cases q <;> simp [hit] at e ih ⊢ <;> omega

theorem Prefix.station :
    ∃x,Holds x (!q) ∧ ∀v,Gap (seed (u++v)) (20*u.length) (machine v x) := by
  induction h with
  | empty => exact ⟨106,rank,fun _ => Gap.refl _⟩
  | @snoc u q n b h e ih =>
    obtain ⟨x,g,r⟩ := ih
    obtain ⟨y,f,t⟩ := update g e
    refine ⟨y,f,fun v => ?_⟩
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,Nat.mul_succ]
    exact (r _).trans (t v)

theorem Prefix.path (v : Word) :
    Path (start (u++v)) (age (u++v) u n) (entry q v n) := by
  unfold age
  apply (firstPass _).join
  induction h generalizing v with
  | empty => exact ⟨rfl,by intro t l;simp at l⟩
  | @snoc u q n b h e ih =>
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      show 2*(u.length+1+(n+b.toNat))=2*(u.length+n)+cost b by
        cases b <;> simp [cost] <;> omega]
    exact (ih _).join (transition _ _ _ _ e)

theorem Prefix.position (v : Word) :
    age (u++v) u n+1=whereAt (u++v) u.length := by
  have a : ∀w z : Word,count (w++z) w.length=count w w.length := by
    intro w z
    induction w with
    | nil => simp [count]
    | cons b w ih => rw [List.cons_append,List.length_cons,count,count,ih]
  have b : ∀w : Word,∀d : Bool,
      count (w++[d]) (w++[d]).length=count w w.length+cost d := by
    intro w d
    induction w with
    | nil => simp [count]
    | cons c w ih =>
      rw [List.cons_append,List.length_cons,count,List.length_cons,count,ih,Nat.add_assoc]
  rw [age,whereAt,a,Nat.add_assoc]
  suffices z : 2*(u.length+n)=count u u.length by rw [z]
  induction h with
  | empty => rfl
  | @snoc u q n d _ _ ih =>
    rw [b,←ih,List.length_append,List.length_singleton]
    cases d <;> simp [cost] <;> omega

end Rule30.ForwardLoom.Seam
