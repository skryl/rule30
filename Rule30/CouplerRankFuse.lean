import Rule30.CouplerRankSwitch
import Rule30.CouplerReedCausal

/-! Reassign only the second Fuse operand, while using the original
clock and its moving coordinates for every parse comparison. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)
open Copper
open Fuse (sender count epoch payload travel setup start)
open Flag (span)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable (n : Nat) (a b : Bool)

def changed :=
  Fuse.retarget (run (start (setup n) a b) (span (setup n))) a (!b)

def view : Row := fun i => changed n a b (i+↑(travel n b))

theorem single :
    let x := run (start (setup n) a b) (span (setup n))
    changed n a b 29=(!(x 29)) ∧ ∀i≠29, changed n a b i=x i := by
  have z := Fuse.received (setup n) a b (Fuse.thick n)
  dsimp only
  refine ⟨?_,?_⟩
  · rw [changed,Fuse.retarget,if_neg (by decide),if_pos rfl,z.2]
  intro i e
  rw [changed,Fuse.retarget]
  split
  · subst i;exact z.1.symm
  rfl

theorem effect :
    Rightmost (view n a b) ((sender n a b).row (epoch n b))
      ((sender n a b).tap (count n+1)-2) := by
  have d := Fuse.address n a b
  constructor
  · rw [view,Fuse.readAt,
      show (sender n a b).tap (count n+1)-2+↑(travel n b)=29 by omega,(single n a b).1]
    simp
  intro i e
  rw [view,Fuse.readAt,(single n a b).2 _ (by omega)]

theorem report (t : Nat) (l : t≤span (setup n)+978) :
    let x := Fuse.encoding.row (Fuse.input n a b)
    let S := span (setup n)
    Reed.sees (Reed.trial x S (changed n a b)) t ↔ t=S+978 ∧ Duo.active a (!b) := by
  rw [Fuse.installed]
  exact Reed.retarget _ _ _ (Fuse.thick n) a (!b) t l

theorem possible (k : Nat) (w : Word) (r : parse (sender n a b) 18 (view n a b) k w=true) :
    let c := sender n a b
    count n=k ∧ (second c (count n) ∨ third c (count n)) :=
  location (j:=count n) (z:=payload n a b) (Fuse.rawAge n a b) (effect n a b) r

theorem three : ∃z,payload n a b=a::b::b::z := by cases b <;> exact ⟨_,rfl⟩

theorem classify (k : Nat) (p q v : Bool) (w : Word)
    (r : parse (sender n a b) 18 (view n a b) k (p::q::v::w)=true) :
    let c := sender n a b
    count n=k ∧ a=p ∧
      ((second c (count n) ∧ b≠q) ∨ (third c (count n) ∧ b=q ∧ b≠v)) := by
  obtain ⟨z,e⟩ := three n a b
  have h : (sender n a b).E+epoch n b=age (count n) (payload n a b) := Fuse.rawAge n a b
  rw [e] at h
  exact complete h (effect n a b) r

theorem excludes (k : Nat) (w : Word) :
    ¬parse (sender n a b) 18 (view n a b) k (a::b::b::w)=true := by
  intro r
  rcases (classify n a b k a b b w r).2.2 with q|q
  · exact q.2 rfl
  exact q.2.2 rfl

theorem requiresSecond (k : Nat)
    (r : parse (sender n a b) 18 (view n a b) k (payload n a (!b))=true) :
    (sender n a b).tap (count n+2)+↑(travel n b)=29 := by
  obtain ⟨w,e⟩ := three n a (!b)
  rw [e] at r
  rcases (classify n a b k a (!b) (!b) w r).2.2 with ⟨q,_⟩|⟨_,q,_⟩
  · unfold second at q
    rw [q]
    exact (by omega : ∀ i j : Int, i+j=31 → i-2+j=29) _ _ (Fuse.address n a b)
  exact False.elim ((by decide : ∀b : Bool, b≠(!b)) b q)

end Rule30.Coupler.Rank
