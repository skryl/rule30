import Rule30.BobbinLogicReturnTransferStages
import Rule30.BobbinLogicReturnCountdown

/-! Every positive timer has an active letter at each end. This is
a restriction on the actual residue word, even for inputs where the
timer has no prescribed internal structure. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer.Edge
open Action (act below rep)
open Drift (Sends Wait flat)
open Reel (ticks)
set_option Elab.async false

variable {i : Digit} {d u v : Tape} {y : Nat}

theorem charged (i : Digit) (g : i=0 ∨ i=2 ∨ i=4) (n : Nat) :
    Wait (15*n) [i] (ticks 1 (5*n)++[i]) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Wait,Nat.mul_succ,Drift.flat.add]
    exact Sends.thenRun ih (add i g n)

theorem one (i : Digit) (e : i≠3) (y : Nat) :
    ∃w,Wait (15*(y+1)) [i] w ∧ (∃b,w=1::b) ∧
      (w=[1] ∨ ∃a,w=a++(ticks 1 5++[i])) := by
  by_cases h : i=1
  · subst i
    exact ⟨[1],Drift.hold _ 1,⟨[],rfl⟩,Or.inl rfl⟩
  have g : i=0 ∨ i=2 ∨ i=4 := (by
    decide : ∀r : Digit,r≠3 → r≠1 → r=0 ∨ r=2 ∨ r=4) i e h
  refine ⟨_,charged i g (y+1),?_,Or.inr ⟨ticks 1 (5*y),?_⟩⟩
  · rw [Nat.mul_succ,Nat.add_comm,Reel.ticks_add,List.append_assoc]
    exact ⟨_,rfl⟩
  rw [Nat.mul_succ,Reel.ticks_add,List.append_assoc]

theorem left (h : ready (i::u) (y+1)) : i=3 := by
  by_cases e : i=3
  · exact e
  obtain ⟨w,g,⟨x,f⟩,_⟩ := one i e y
  have a : below ([i]++u) (flat (15*(y+1)))=trigger := h.2
  rw [Action.below.product,g.2,f] at a
  cases a

theorem right (h : ready (u++[i]) (y+1)) : i=3 := by
  by_cases e : i=3
  · exact e
  obtain ⟨w,g,_,f⟩ := one i e y
  have z := h.1
  rw [Action.append] at z
  have k := Stack.Countdown.cancel (z.trans g.1.symm)
  have a := h.2
  rw [Action.below.product,k,g.2] at a
  rcases f with f|⟨b,f⟩
  · rw [f] at a
    have q := congrArg List.reverse a
    rw [List.reverse_append] at q
    cases q
  rw [f] at a
  have q := congrArg List.reverse a
  rw [List.reverse_append,List.reverse_append,List.reverse_append] at q
  cases q

theorem present (h : ready d y) : d≠[] := by
  intro e
  subst d
  have z := (Sends.empty _).2.symm.trans h.2
  cases z

theorem both (h : ready d (y+1)) :
    (∃a,d=3::a) ∧ (∃b,d=b++[3]) := by
  have q := present h
  constructor
  · cases d with
    | nil => contradiction
    | cons i a => exact ⟨a,by rw [left h]⟩
  obtain ⟨b,i,rfl,_⟩ := Action.split (xs:=d) (k:=d.length-1) (by
    have z : 0<d.length := by cases d <;> simp_all
    omega)
  exact ⟨b,by rw [right h]⟩

theorem sharedLeft (h : ready (d++u) 0) (g : ready (d++v) (y+1)) : d=[] := by
  cases d with
  | nil => rfl
  | cons i w =>
    have e : i=3 := left (u:=w++v) g
    have a : (i::w)++u=trigger := h.2
    rw [e] at a
    cases a

theorem sharedRight (h : ready (u++d) 0) (g : ready (v++d) (y+1)) : d=[] := by
  by_cases e : d=[]
  · exact e
  obtain ⟨w,i,rfl,_⟩ := Action.split (xs:=d) (k:=d.length-1) (by
    have z : 0<d.length := by cases d <;> simp_all
    omega)
  rw [←List.append_assoc] at g
  have a : u++(w++[i])=trigger := h.2
  rw [right g] at a
  have q := congrArg List.reverse a
  rw [List.reverse_append,List.reverse_append] at q
  cases q

/-- A zero timer cannot be turned into a positive timer by inserting
one arbitrary word anywhere in its residue list. -/
theorem insertion (h : ready (u++v) 0) (g : ready (u++d++v) (y+1)) : False := by
  have r := sharedRight h g
  rw [List.append_assoc] at g
  have l := sharedLeft h g
  exact present h (by rw [l,r];rfl)

/-- No count function works, including a geometric count of blocks. -/
theorem powers (l w r : Tape) (j k : Nat)
    (h : ready (l++rep w j++r) 0) (g : ready (l++rep w k++r) (y+1)) : False := by
  have a := sharedRight h g
  rw [List.append_assoc] at h g
  have b := sharedLeft h g
  rw [a,b,List.nil_append,List.append_nil] at h g
  cases j with
  | zero => exact present h rfl
  | succ j =>
    cases k with
    | zero => exact present g rfl
    | succ k =>
      rw [rep] at h g
      have e := sharedLeft h g
      have z (n : Nat) : rep w n=[] := by
        induction n with
        | zero => rfl
        | succ n ih => rw [rep,ih,e];rfl
      exact present h (by rw [z,e];rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer.Edge
