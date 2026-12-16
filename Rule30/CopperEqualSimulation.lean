import Rule30.CopperEqualEncode

/-! Follow either word through its own Binary commands with a common
stride. The positive branch stops at the first guarded read. The
other branch continues indefinitely. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Queue.Binary (State parse Move)

open Loop (token pairs writes abundant snoc sizePairs flag)
open Pad (program first second)
def time (n : Nat) (b : Bool) (i : Nat) := 3*strobe n b i

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ n b i, (b=true ∨ i≤count n) ∧ s=current n b i ∧
    x=run (start (setup n) b) (time n b i)

variable (n : Nat) (b : Bool)

theorem initialTime : time n b 0=0 := by
  change 3*(age 0 (input n b)-age 0 (input n b))=0
  rw [Nat.sub_self,Nat.mul_zero]

theorem contactTime : time n false (count n)=date (setup n) := timing n

theorem available (i : Nat) (l : b=true ∨ i≤count n) : live program (input n b) (i+1) := by
  rcases l with rfl|e
  · exact fun j _ => (continuing n j).1
  exact fun j u => alive n b j (by omega)

theorem prior (i : Nat) (l : i≤count n) : time n false i ≤ date (setup n) := by
  rw [←contactTime]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Queue.Binary.earlier (loaded n false) rfl
    (show live program (input n false) (count n) from fun j u => (beforeMark n false j u).1) e)

def simulation : Simulation CTS.next guarded detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    cases b with
    | true => exact False.elim ((continuing n i).2 m)
    | false =>
      have f : i=count n := by
        have z : ¬i<count n := fun l => (beforeMark n false i l).2 m
        simp at h;omega
      refine ⟨73,?_⟩
      rw [←run_add,f,contactTime]
      exact (ringing (setup n)).1
  advance := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    obtain ⟨_,_,k,p,_,e,_⟩ := advance n b i (available n b i h)
    have y : b=true ∨ i<count n := by
      rcases h with z|l
      · exact Or.inl z
      rcases Nat.eq_or_lt_of_le l with rfl|e
      · cases b
        · exact False.elim (m (marked n))
        exact Or.inl rfl
      exact Or.inr e
    have stepTime : time n b i+3*k=time n b (i+1) := by
      unfold time
      rw [←Nat.mul_add,e]
    refine ⟨3*k,by omega,⟨n,b,i+1,y.imp_right (by omega),?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,stepTime]
    intro j l a
    rw [←run_add] at a
    cases b with
    | true => exact forever (setup n) _ a
    | false =>
      have u := prior n (i+1) (by simp at y;omega)
      exact (ringing (setup n)).2 _ (by unfold report;omega) a

theorem begins : simulation.Rel (first (input n b)) (encoding.row (input n b)) :=
  ⟨n,b,0,Or.inr (Nat.zero_le _),rfl,by rw [initialTime,installed];rfl⟩

end Rule30.Copper.Equal
