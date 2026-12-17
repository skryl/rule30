import Rule30.BobbinLogicBranchRows

/-! Correct all five child words independently once a local interchange
of 0 and 3 is available. Digits 0, 1 and 2 become a single 0. Digit 4
becomes two 0s. Digit 3 stays 3. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act rep)
set_option Elab.async false

def normal (r : Digit) : Tape := if r=3 then [3] else if r=4 then [0,0] else [0]

def aliasOf (r : Digit) : Tape :=
  match r.val with
  | 0 => [0]
  | 1 => lever 2
  | 2 => lever 1
  | 3 => [3]
  | _ => lever 2++lever 3

theorem aliasOf.cursor (i r : Digit) : send i [r]=send i (aliasOf r) := by
  decide +revert +kernel

theorem aliasOf.same (n : Nat) (r : Digit) : Same n [r] (aliasOf r) := by
  intro s _
  cases s with
  | nil => rfl
  | cons i t => rw [act,act,cursor]

theorem noShift (n : Nat) : Same n (rep [3] 5) [] := by
  have e (i : Digit) : send i (rep [3] 5)=send i [] := by decide +revert
  intro s _
  cases s with
  | nil => rfl
  | cons i t => rw [act,act,e]

variable {R : Rel} {n : Nat}

theorem commute (h : Valid n R) (p : R [0,3] [3,0]) (k : Nat) :
    R (rep [3] k++[0]) ([0]++rep [3] k) := by
  induction k with
  | zero => exact h.refl _
  | succ k ih =>
    rw [rep,List.append_assoc]
    refine h.trans (h.left _ ih) ?_
    exact h.right (h.sym p) _

theorem lever.plain (h : Valid n R) (p : R [0,3] [3,0]) (d : Digit) :
    R (lever d) [0] := by
  rw [lever]
  refine h.trans (h.right (commute h p _) _) ?_
  rw [List.append_assoc,←Action.rep.add,Nat.add_sub_of_le (Nat.le_of_lt d.isLt)]
  exact h.trim (h.extendsSame (noShift n)) _

theorem simplify (h : Valid n R) (p : R [0,3] [3,0]) (r : Digit) : R [r] (normal r) := by
  refine h.trans (h.extendsSame (aliasOf.same n r)) ?_
  have z : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := (show ∀d : Digit,d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by decide) _
  rcases z with rfl|rfl|rfl|rfl|rfl
  · exact h.refl _
  · exact lever.plain h p 2
  · exact lever.plain h p 1
  · exact h.refl _
  · exact h.both (lever.plain h p 2) (lever.plain h p 3)

def Independent (n : Nat) (R : Rel) := ∀i,Local n R i [0,3] [3,0]

theorem correct (h : Valid n R) (f g : Digit → Tape)
    (p : ∀i,Local n R i (f i) (g i)) (s : Tape) :
    ∃w,Quiet w ∧ Null n w ∧ ∀i,R (sec w i++f i) (if i ∈ s then g i else f i) := by
  induction s with
  | nil =>
    refine ⟨[],Quiet.empty,Null.empty _,?_⟩
    intro i
    rw [if_neg (List.not_mem_nil : i ∉ ([] : Tape))]
    exact h.refl _
  | cons j s ih =>
    by_cases a : j ∈ s
    · obtain ⟨w,q,nw,b⟩ := ih
      exact ⟨w,q,nw,fun i => by simpa only [List.mem_cons,show i=j ∨ i ∈ s ↔ i ∈ s from
        ⟨fun h => h.elim (fun e => e.symm ▸ a) id,Or.inr⟩] using b i⟩
    obtain ⟨w,q,nw,b⟩ := ih
    obtain ⟨v,r,nv,u,z⟩ := p j
    refine ⟨v++w,r.append q,nv.append nw,?_⟩
    intro i
    rw [sec.append r,List.append_assoc]
    refine h.trans (h.left _ (b i)) ?_
    by_cases e : i=j
    · subst i
      rw [if_neg a,if_pos List.mem_cons_self]
      exact u
    simp only [List.mem_cons,e,false_or]
    exact h.right (z i e) _

theorem all (h : Valid n R) (f g : Digit → Tape)
    (p : ∀i,Local n R i (f i) (g i)) : ∃w,Quiet w ∧ Null n w ∧ ∀i,R (sec w i++f i) (g i) := by
  obtain ⟨w,q,nw,b⟩ := correct h f g p [0,1,2,3,4]
  refine ⟨w,q,nw,?_⟩
  intro i
  simpa only [if_pos ((show ∀j : Digit,j∈[0,1,2,3,4] by decide) i)] using b i

theorem row (h : Valid n R) (p : Independent n R) (r : Digit) :
    ∃w,Quiet w ∧ ∀j,R (sec w j) (normal (j+r)) := by
  obtain ⟨w,q,_,b⟩ := all h (fun j => [j+r]) (fun j => normal (j+r))
    (fun j => simplify (localValid h j) (p j) _)
  refine ⟨w++lever r,q.append (lever.quiet _),?_⟩
  intro j
  rw [sec.append q,show sec (lever r) j=[j+r] from congrArg State.ones (lever.spec r j)]
  exact b j

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
