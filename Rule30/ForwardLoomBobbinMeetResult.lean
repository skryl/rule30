import Rule30.ForwardLoomBobbinMeet
import Rule30.ForwardLoomBobbinRaceFocus

/-! The first clock contact writes a single test bit in the target.
Equality gives a fixed 13-bit tape, followed by exhaustion. Distinct
integers leave a permanent 3-free tail at phase four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Meet
open HiddenTile.Ivy.Fifo (Word line)

def seed (i j : Nat) := Race.pack (plan i j [0])
def contact (i j : Nat) := stamp (seed i j) (2+2*min i j)
def date (i j : Nat) := stamp (seed i j) (2+2*min i j+1)
def flag : Word := [false,false,false,false,false,false,false,false] ++ P

theorem written (i j : Nat) :
    ∃z,read (seed i j) (date i j)=
      ⟨if i=j then 3 else 4,z++[if i=j then 3 else 4]⟩ ∧
      (i=j → z=[]) ∧ (i≠j → Live z) := by
  obtain ⟨z,a,b,c⟩ := dispatch i j [0] (by unfold Deadline.Soft;decide)
  refine ⟨z,?_,b,c⟩
  rw [date,exact,seed,show 2+2*min i j+1=2+(2*min i j+1) by omega,
    turns.add,Race.installed,a]
  split <;> rfl

theorem survives (i j : Nat) (d : i≠j) (t : Nat) :
    line source (seed i j) t≠[] := by
  obtain ⟨z,a,_,b⟩ := written i j
  rw [if_neg d] at a
  have l := b d
  have e : turns (scan 0 (seed i j)) (2+2*min i j+1+1)=⟨4,(send 4 z).ones++[1,2]⟩ := by
    rw [turns,←exact,←date,a,turn,send.append,l.1]
    rfl
  apply Race.permanent e _ t
  refine ⟨by simp,?_⟩
  intro r m
  exact (List.mem_append.mp m).elim (l.2.2 r) ((show ∀r∈([1,2] : Tape),r≠3 by decide) r)

theorem arrival (i : Nat) :
    phase (date i i)=0 ∧ line source (seed i i) (date i i)=flag := by
  have a : read (seed i i) (contact i i)=⟨0,together++[0]⟩ := by
    rw [contact,Nat.min_self,seed]
    exact Race.recorded ((matched i).append (holds (by unfold Deadline.Soft;decide) i))
  rw [date,stamp,←contact,produced,a]
  refine ⟨?_,rfl⟩
  rw [←scan.write]
  exact congrArg State.write a

theorem done (t : Nat) : line source flag t=[] ↔ 14≤t := by
  constructor
  · intro e
    apply Nat.le_of_not_gt
    intro l
    have h := Bobbin.blank _ _ (13-t) e
    rw [Nat.add_sub_of_le (by omega),show line source flag 13=[false] by decide] at h
    contradiction
  intro l
  have h := Bobbin.blank _ _ (t-14) (show line source flag 14=[] by decide)
  rwa [Nat.add_sub_of_le l] at h

theorem first (i t : Nat) : line source (seed i i) t=[] ↔ date i i+14≤t := by
  obtain ⟨p,a⟩ := arrival i
  by_cases e : t≤date i i
  · refine iff_of_false ?_ (by omega)
    intro g
    have h := Bobbin.blank _ _ (date i i-t) g
    rw [Nat.add_sub_of_le e,a] at h
    contradiction
  have h := Race.restart (seed i i) _ p (t-date i i)
  rw [Nat.add_sub_of_le (by omega),a] at h
  rw [h,done]
  omega

theorem terminal (i j t : Nat) :
    line source (seed i j) t=[] ↔ i=j ∧ date i j+14≤t := by
  by_cases e : i=j
  · subst j;simpa using first i t
  exact iff_of_false (survives _ _ e _) (fun h => e h.1)

theorem equal (i j : Nat) :
    (∃t,line source (seed i j) t=[]) ↔ i=j := by
  constructor
  · rintro ⟨t,h⟩
    exact ((terminal i j t).mp h).1
  exact fun h => ⟨_,(terminal i j _).mpr ⟨h,Nat.le_refl _⟩⟩

theorem size (i j : Nat) :
    (seed i j).length≤30*(35*i^3+35*j^3+9)+21 := by
  rw [seed,Race.pack,Fifo.load.length,(Deadline.marks _).1,plan,clocks,
    List.length_append,List.length_append,List.length_cons,List.length_nil]
  have := Cubic.cubic i 4
  have := Cubic.cubic j 4
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Meet
