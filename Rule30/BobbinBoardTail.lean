import Rule30.ForwardLoomBobbinFifo

/-! A source-only test for the short suffixes allowed by an early
physical response. The first two waves of births already constrain
every high on the tape. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.BoardTail
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
set_option maxRecDepth 12000

def work (q : Digit) (xs : Tape) :=
  (children xs).length+(children (send q xs).ones).length

def single (q r : Digit) :=
  (birth r).length+(children (put q r)).length

def onlyThree (xs : Tape) := ∀ r∈xs,r=3

def lastChance (q r : Digit) :=
  (r=0 ∧ q=3) ∨ (r=1 ∧ q=1) ∨ (r=2 ∧ q=2)

theorem split (q r : Digit) (xs : Tape) :
    work q (r::xs)=single q r+work (next q r) xs := by
  simp only [work,single,send.cons,pre,children,List.flatMap_cons,
    List.flatMap_append,List.length_append]
  omega

theorem fees (q r : Digit) :
    1≤single q r ∧ (r≠3 → 6≤single q r ∧ (single q r≤6 → lastChance q r)) := by
  unfold lastChance
  decide +revert

theorem enough (q : Digit) (xs : Tape) : xs.length≤work q xs := by
  induction xs generalizing q with
  | nil => exact Nat.zero_le _
  | cons r xs ih =>
    rw [split,List.length_cons]
    have := (fees q r).1
    have := ih (next q r)
    omega

theorem cheap {q : Digit} {xs : Tape} (h : work q xs≤6) :
    onlyThree xs ∨ ∃ r, xs=[r] ∧ lastChance q r ∧ work q xs=6 := by
  induction xs generalizing q with
  | nil => exact Or.inl (by simp [onlyThree])
  | cons r xs ih =>
    rw [split] at h
    have a := fees q r
    by_cases e : r=3
    · rcases ih (q:=next q r) (by omega) with g|⟨_,_,_,_⟩
      · exact Or.inl (by simpa [onlyThree,e] using g)
      omega
    obtain ⟨u,l⟩ := a.2 e
    have := enough (next q r) xs
    have v : xs=[] := List.length_eq_zero_iff.mp (by omega)
    exact Or.inr ⟨r,by rw [v],l (by omega),by rw [split];omega⟩

theorem simple {xs : Tape} (g : onlyThree xs) (q : Digit) :
    (children xs).length=xs.length ∧ (send q xs).ones=[] := by
  induction xs generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons r xs ih =>
    have e := g r List.mem_cons_self
    subst r
    have z := ih (fun a l => g a (List.mem_cons_of_mem _ l)) (next q 3)
    constructor
    · rw [children,List.flatMap_cons,List.length_append,List.length_cons,
        show (birth 3).length=1 from rfl,Nat.add_comm]
      exact congrArg (·+1) z.1
    rw [send.cons]
    exact z.2

variable {w : Word} {t k : Nat}

theorem high {x : Word} (g : onlyThree (read w t).ones)
    (e : line source w t=true::x) : phase t=3 := by
  apply g
  rw [read,e,scan]
  exact List.mem_cons_self

theorem carry (g : onlyThree (read w t).ones) :
    onlyThree (read w (t+1)).ones := by
  rw [read,tick,show table source t=birth (phase t) from rfl,phase.add]
  cases l : line source w t with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons a x =>
    cases a
    · rw [read,l,scan] at g
      exact g
    have e := high g l
    rw [read,l,scan] at g
    rw [takeOne,if_pos rfl,scan.append,show birth (phase t)=[false] by rw [e];rfl]
    intro r h
    apply g
    apply List.mem_cons_of_mem
    change r∈(scan (phase t+1) x).ones++[] at h
    simpa using h

theorem quiet (g : onlyThree (read w t).ones) (n : Nat) :
    onlyThree (read w (t+n)).ones ∧
      ∀ x,line source w (t+n)=true::x → table source (t+n)=[false] := by
  have v : onlyThree (read w (t+n)).ones := by
    induction n with
    | zero => exact g
    | succ n ih => exact carry ih
  refine ⟨v,fun x e => ?_⟩
  change birth (phase (t+n))=[false]
  rw [high v e]
  rfl

theorem room (l : t≤k) (e : line source w k=[]) :
    t+(line source w t).length≤k := by
  have h (u : Nat) : u+(line source w u).length≤u+1+(line source w (u+1)).length := by
    rw [tick]
    cases line source w u with
    | nil => simp [takeOne]
    | cons b x => cases b <;> simp [takeOne] <;> omega
  have mono : ∀ b,t≤b → t+(line source w t).length≤b+(line source w b).length := by
    intro b y
    induction y with
    | refl => exact Nat.le_refl _
    | step z ih => exact Nat.le_trans ih (h _)
  simpa [e] using mono k l

theorem twoWaves (l : t≤k) (e : line source w k=[]) :
    t+(line source w t).length+work (read w t).write (read w t).ones≤k := by
  have a := room l e
  have b := room a e
  have c := room b e
  rw [produced w (t+(line source w t).length),generation,produced] at c
  rw [work,←Nat.add_assoc]
  exact c

theorem endDate (l : t≤k) (live : ∀ j<k,line source w j≠[]) (e : line source w k=[])
    (h : onlyThree (read w t).ones) :
    k=t+(line source w t).length+(read w t).ones.length := by
  have b := room (room l e) e
  have s := simple h (read w t).write
  let j := t+(line source w t).length
  have d := produced w j
  rw [show read w j=turn (read w t) from generation w t,turn,s.2] at d
  have z : j+(line source w j).length=k :=
    Nat.le_antisymm b (Nat.le_of_not_lt (fun u => live _ u d))
  unfold j at z
  rw [produced,s.1] at z
  exact z.symm

end Rule30.ForwardLoom.Bobbin.Fifo.BoardTail
