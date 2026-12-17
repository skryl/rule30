import Rule30.BobbinSeamSwitch
import Rule30.BobbinPopsGrowth

/-! A persistent phase-four marker gives truly unbounded raw binary length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def Ripe (s : State) := s.write=4 ∧ 3∉s.ones ∧ 4∈s.ones

def hop (r : Digit) : Digit := if r=4 then 2 else if r=2 then 0 else if r=0 then 4 else 1

theorem tone (r : Digit) (l : r≠3) :
    3∉put 4 r ∧ hop r∈put 4 r ∧ (put 4 r).length=1+(if r=4 then 1 else 0) := by
  decide +revert +kernel

theorem quiet (a : 3∉x) :
    (send 4 x).write=4 ∧ 3∉(send 4 x).ones ∧
    x.length≤(send 4 x).ones.length := by
  induction x with
  | nil => exact ⟨rfl,by decide,Nat.le_refl _⟩
  | cons r x ih =>
    have l : r≠3 := by intro e;subst r;exact a List.mem_cons_self
    obtain ⟨b,c,d⟩ := ih (fun z => a (List.mem_cons_of_mem _ z))
    have f := tone r l
    rw [send.cons,next,if_neg l]
    simp only [pre,List.mem_append,List.length_append,List.length_cons]
    exact ⟨b,fun g => g.elim f.1 c,by omega⟩

theorem marked (a : 3∉x) (b : p∈x) :
    hop p∈(send 4 x).ones ∧
    x.length+(if p=4 then 1 else 0)≤(send 4 x).ones.length := by
  obtain ⟨y,z,rfl⟩ := List.append_of_mem b
  simp only [List.mem_append,List.mem_cons,not_or] at a
  have d : p≠3 := Ne.symm a.2.1
  have f := tone p d
  obtain ⟨e,_,l⟩ := quiet a.1
  have t := (quiet a.2.2).2.2
  rw [send.append,e,send.cons,next,if_neg d]
  simp only [pre,List.mem_append,List.length_append,List.length_cons]
  exact ⟨Or.inr (Or.inl f.2.1),by omega⟩

theorem Ripe.third {s : State} (g : Ripe s) :
    Ripe (turns s 3) ∧ s.ones.length<(turns s 3).ones.length := by
  have e := quiet g.2.1
  have u := marked g.2.1 g.2.2
  have f := quiet e.2.1
  have v := marked e.2.1 u.1
  have l := quiet f.2.1
  have w := marked f.2.1 v.1
  have d := u.2
  change s.ones.length+1≤_ at d
  simp only [turns,turn,g.1,e.1,f.1]
  exact ⟨⟨l.1,l.2.1,w.1⟩,by omega⟩

theorem Ripe.many {s : State} (g : Ripe s) (n : Nat) :
    Ripe (turns s (3*n)) ∧ n≤(turns s (3*n)).ones.length := by
  induction n with
  | zero => exact ⟨g,Nat.zero_le _⟩
  | succ n ih =>
    rw [Nat.mul_succ,turns.add]
    exact ⟨ih.1.third.1,Nat.lt_of_le_of_lt ih.2 ih.1.third.2⟩

theorem Ripe.growing (a : Ripe (turns (read w t) k)) : Pops.Growing w := by
  intro T L
  have power (r : Nat) : ∃ j,read w j=turns (read w t) r := by
    induction r with
    | zero => exact ⟨t,rfl⟩
    | succ r ih =>
      obtain ⟨j,h⟩ := ih
      exact ⟨_,(generation w j).trans (congrArg turn h)⟩
  let n := L+Pops.frontier w T+1
  obtain ⟨j,h⟩ := power (k+3*n)
  rw [turns.add] at h
  have e := (a.many n).2
  rw [←h] at e
  have size (z : Word) (p : Digit) : (scan p z).ones.length≤z.length := by
    induction z generalizing p with
    | nil => exact Nat.le_refl _
    | cons b z ih =>
      have := ih (p+1)
      cases b <;> simp [scan,pre] <;> omega
  have d : (read w j).ones.length≤(line source w j).length := size _ _
  refine ⟨j,?_,by unfold n at e;omega⟩
  by_cases b : j≤T
  · have u := Pops.frontier.mono w b
    unfold n at e
    unfold Pops.frontier at u e
    omega
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
