import Rule30.ForwardLoomBobbinDeadlineCompare

/-! X/Y installation, exact first empty command and an input-size
bound on the command cost. The clocks need no comparison bound. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
open HiddenTile.Ivy.Fifo (Word line)

def seed (j : Nat) (xs : List Nat) := Race.pack (script j xs)
def date (j : Nat) (xs : List Nat) := stamp (seed j xs) (3+(2*j+1))

theorem classified (j : Nat) (xs : List Nat) :
    (∃t,line source (seed j xs) t=[]) ↔ Meets xs j := by
  rw [seed,halt,Depth.drop _ 2,Race.installed,decision]

theorem continuation (j : Nat) (xs : List Nat) (k : Nat) :
    line source (seed j xs) (stamp (seed j xs) (3+k))=
      children (turns ⟨0,script j xs⟩ k).ones := by
  rw [show 3+k=2+k+1 by omega,stamp,produced,exact,turns.add,seed,Race.installed]

theorem still (j : Nat) (xs : List Nat) :
    line source (seed j xs) (stamp (seed j xs) (3+2*j))≠[] := by
  obtain ⟨u,b,c,_⟩ := atDeadline j xs
  rw [continuation,b.done]
  change children u≠[]
  cases u with
  | nil => contradiction
  | cons r rs =>
    have a : ∀x : Digit,birth x≠[] := by decide
    exact fun h => a r (List.flatMap_eq_nil_iff.mp h _ List.mem_cons_self)

theorem ends (j : Nat) (xs : List Nat) (h : Meets xs j) :
    line source (seed j xs) (date j xs)=[] := by
  obtain ⟨v,b,_,d⟩ := tested j xs
  rw [date,continuation,b,(d.mpr h)]
  rfl

theorem terminal (j : Nat) (xs : List Nat) (t : Nat) :
    line source (seed j xs) t=[] ↔ Meets xs j ∧ date j xs≤t := by
  let w := seed j xs
  let m := stamp w (3+2*j)
  have b : date j xs=m+(line source w m).length := rfl
  constructor
  · intro e
    refine ⟨(classified j xs).mp ⟨t,e⟩,?_⟩
    by_cases h : t≤m
    · have f := Bobbin.blank w t (m-t) e
      rw [Nat.add_sub_of_le h] at f
      exact False.elim (still j xs f)
    rw [b]
    apply Nat.le_of_not_gt
    intro l
    have f := offset w _ [] m (t-m) (List.append_nil _).symm (by omega)
    rw [Nat.add_sub_of_le (by omega)] at f
    exact f.1 e
  rintro ⟨e,h⟩
  have g := Bobbin.blank _ _ (t-date j xs) (ends j xs e)
  rwa [Nat.add_sub_of_le h] at g

theorem noGrowth (u : Tape) (h : noFour u) (q : Digit) :
    (send q u).ones.length≤u.length := by
  induction u generalizing q with
  | nil => exact Nat.le_refl _
  | cons r u ih =>
    have a : ∀q r : Digit,r≠4 → (put q r).length≤1 := by decide
    have u1 := a q r (h r List.mem_cons_self)
    have u2 := ih (fun d e => h d (List.mem_cons_of_mem r e)) (Fifo.next q r)
    rw [send.cons,pre,List.length_cons]
    simp only [List.length_append]
    omega

theorem capped (j : Nat) (xs : List Nat) (k : Nat) (l : k≤2*j+1) :
    (turns ⟨0,script j xs⟩ k).ones.length≤(script j xs).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [turns,turn]
    exact Nat.le_trans (noGrowth _ (clean _ _ _ (by omega)) _) (ih (by omega))

theorem short (u : Tape) : (children u).length≤5*u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons r u ih =>
    have h : ∀r : Digit,(birth r).length≤5 := by decide
    rw [children,List.flatMap_cons,←children,List.length_append,List.length_cons,
        Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (h r)

theorem marks (u : Tape) :
    (u.flatMap Race.mark++Depth.tail).length=6*u.length+4 ∧
    (printed (u.flatMap Race.mark++Depth.tail)).length=10*u.length+4 := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons r u ih =>
    have a : ∀r : Digit,(Race.mark r).length=6 ∧ (printed (Race.mark r)).length=10 := by
      decide
    rw [List.flatMap_cons,List.append_assoc,List.length_append,ih.1,(a r).1,
        printed,List.flatMap_append,←printed,←printed,List.length_append,(a r).2,
        ih.2,List.length_cons]
    omega

theorem input_length (j : Nat) (xs : List Nat) :
    (seed j xs).length=30*(script j xs).length+21 := by
  rw [seed,Race.pack,load.length,(marks _).1];omega

theorem start (j : Nat) (xs : List Nat) :
    stamp (seed j xs) 3=70*(script j xs).length+45 := by
  rw [show (3 : Nat)=2+1 from rfl,stamp,seed,Race.pack,time,printedAt,
      (marks _).1,(marks _).2]
  omega

theorem time_cost (j : Nat) (xs : List Nat) (k : Nat) (l : k≤2*j+1) :
    stamp (seed j xs) (3+k)≤(70+5*k)*(script j xs).length+45 := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [show 3+(k+1)=3+k+1 by omega,stamp,continuation]
    have a := Nat.le_trans (short _) (Nat.mul_le_mul_left 5 (capped j xs k (by omega)))
    have b := ih (by omega)
    rw [show 70+5*(k+1)=70+5*k+5 by omega,Nat.add_mul]
    omega

theorem polynomial (j : Nat) (xs : List Nat) :
    (seed j xs).length≤30*(35*j^3+4+charge xs)+21 ∧
    date j xs≤(75+10*j)*(35*j^3+4+charge xs)+45 := by
  have f := time_cost j xs (2*j+1) (Nat.le_refl _)
  rw [show 70+5*(2*j+1)=75+10*j by omega] at f
  rw [input_length,date]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (size j xs)) _,
    Nat.le_trans f (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size j xs)) _)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
