import Rule30.ForwardLoomBobbinDeadlineClock

/-! Test whether an arbitrary list of independently installed timers
has completed by an independently installed deadline. The test consumes
one sweep, on a schedule that depends only on the deadline. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
open Cubic

def bank (xs : List Nat) := xs.flatMap fun i => release i 5
def script (j : Nat) (xs : List Nat) := release j 4 ++ bank xs
def Meets (xs : List Nat) (j : Nat) := ∀i∈xs,i≤j
def noFour (u : Tape) := ∀r∈u,r≠4

theorem empty : Ready [] := (show Soft [] by simp [Soft]).ready

theorem five : Ready [3,3,3,3,3] := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_,?_⟩⟩ <;> decide

theorem one (i j : Nat) :
    ∃v,Runs (2*j) (release i 5) v ∧ Ready v ∧ ((send 4 v).ones=[] ↔ i≤j) := by
  by_cases h : j<i
  · obtain ⟨v,c,d⟩ := waiting i 5 (by decide) j h
    exact ⟨v,c,d.1,iff_of_false d.2 (by omega)⟩
  by_cases e : i=j
  · subst i
    exact ⟨_,releaseAt _ _,five,iff_of_true rfl (by omega)⟩
  have a := ((releaseAt i 5).chain
    (Runs.step (show send 0 (Cubic.pulse 5)=⟨0,[]⟩ from rfl))).chain
      (Runs.neutral (2*j-(2*i+1)))
  rw [Nat.add_sub_of_le (by omega)] at a
  exact ⟨_,a,empty,iff_of_true rfl (by omega)⟩

theorem all (xs : List Nat) (j : Nat) :
    ∃v,Runs (2*j) (bank xs) v ∧ Ready v ∧ ((send 4 v).ones=[] ↔ Meets xs j) := by
  induction xs with
  | nil => exact ⟨[],Runs.neutral _,empty,iff_of_true rfl (by simp [Meets])⟩
  | cons i xs ih =>
    obtain ⟨u,b,c,d⟩ := one i j
    obtain ⟨v,x,y,z⟩ := ih
    rw [bank,List.flatMap_cons,←bank]
    refine ⟨_,b.append x,c.join y,?_⟩
    rw [out c.clear.write,List.append_eq_nil_iff,d,z]
    simp [Meets]

theorem before (j : Nat) (xs : List Nat) (t : Nat) (l : t<j) :
    ∃u,Runs (2*t) (script j xs) u ∧ Awake u := by
  obtain ⟨u,a,b⟩ := waiting j 4 (by decide) _ l
  obtain ⟨v,c,d,_⟩ := all xs t
  exact ⟨_,a.append c,b.join d⟩

theorem atDeadline (j : Nat) (xs : List Nat) :
    ∃u,Runs (2*j) (script j xs) u ∧ u≠[] ∧ noFour u ∧
      (send 0 u).write=4 ∧ (∀r∈(send 0 u).ones,r≠3) ∧
      ((send 0 u).ones=[] ↔ Meets xs j) := by
  obtain ⟨v,b,c,d⟩ := all xs j
  refine ⟨_,(releaseAt j 4).append b,by exact List.cons_ne_nil _ _,?_,?_⟩
  · intro r m
    exact (List.mem_append.mp m).elim
      ((show ∀r∈Cubic.pulse 4,r≠4 by decide) r) (c.flat.old r)
  rw [send.append,show send 0 (Cubic.pulse 4)=⟨4,[]⟩ from rfl,pre.nil]
  exact ⟨c.clear.write,c.clear.safe,d⟩

theorem tested (j : Nat) (xs : List Nat) :
    ∃v,turns ⟨0,script j xs⟩ (2*j+1)=⟨4,v⟩ ∧
      (∀r∈v,r≠3) ∧ (v=[] ↔ Meets xs j) := by
  obtain ⟨u,b,_,_,c,d,e⟩ := atDeadline j xs
  refine ⟨_,?_,d,e⟩
  rw [turns,b.done,turn]
  exact congrArg (fun p => State.mk p (send 0 u).ones) c

theorem decision (j : Nat) (xs : List Nat) :
    drains ⟨0,script j xs⟩ ↔ Meets xs j := by
  obtain ⟨v,b,c,d⟩ := tested j xs
  rw [Depth.drop _ (2*j+1),b,←d]
  constructor
  · rintro ⟨m,h⟩
    by_cases e : v=[]
    · exact e
    exact False.elim (Depth.survives _ ⟨e,c⟩ m h)
  exact fun h => ⟨0,h⟩

theorem clean (j : Nat) (xs : List Nat) (k : Nat) (l : k≤2*j) :
    noFour (turns ⟨0,script j xs⟩ k).ones := by
  by_cases h : k=2*j
  · obtain ⟨u,a,_,b,_⟩ := atDeadline j xs
    rw [h,a.done]
    exact b
  obtain ⟨u,a,b⟩ := before j xs (k/2) (by omega)
  rw [show k=2*(k/2)+k%2 by omega,turns.add,a.done]
  rcases (show k%2=0 ∨ k%2=1 by omega) with e|e <;> rw [e]
  · exact b.1.flat.old
  exact b.1.flat.new

def charge (xs : List Nat) := (xs.map (fun i => 35*i^3+5)).sum

theorem charge_bound (xs : List Nat) : (bank xs).length≤charge xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [bank,List.flatMap_cons,←bank,List.length_append,
      show charge (i::xs)=35*i^3+5+charge xs by simp [charge]]
    exact Nat.add_le_add (cubic _ _) ih

theorem size (j : Nat) (xs : List Nat) :
    (script j xs).length≤35*j^3+4+charge xs := by
  rw [script,List.length_append]
  exact Nat.add_le_add (cubic _ _) (charge_bound _)

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
