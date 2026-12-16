import Rule30.CopperDuoEncode

/-! One setup tick is charged to the first transition. The guarded simulation
follows the quiet branch forever, including all later writes. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

open Queue.Binary (State parse Move)
def time (n : Nat) (a b : Bool) (i : Nat) :=
  if i=0 then 0 else 1+(scale n).P*strobe n a b i

def allowed (n : Nat) (a b : Bool) (i : Nat) := ¬active a b ∨ i≤count n

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ n a b i, allowed n a b i ∧ s=current n a b i ∧
    x=run (start (setup n) a b) (time n a b i)

variable (n : Nat) (a b : Bool)

theorem initialTime : time n a b 0=0 := by simp [time]

theorem sharedTime (i : Nat) (l : i≤count n) : time n a b i=time n false false i := by
  rw [time,time,common _ _ _ _ l]

theorem contactTime : time n a b (count n)=Loop.span (setup n) := by
  rw [time,if_neg (by unfold count;omega),timing]

theorem available (i : Nat) (l : allowed n a b i) : live program (input n a b) (i+1) := by
  rcases l with h|e
  · obtain ⟨rfl,rfl⟩ := negative h
    exact fun j _ => productive n j
  exact fun j u => alive n a b j (by omega)

theorem increases (i j : Nat) (l : i<j) (m : allowed n a b j) : time n a b i<time n a b j := by
  have e : strobe n a b i < strobe n a b j :=
    Queue.Binary.earlier (loaded n a b) rfl
      (show live program (input n a b) j from fun u h => available n a b j m u (by omega)) l
  have p := (scale n).odd
  have z := Nat.mul_lt_mul_of_pos_left e (show 0<(scale n).P by omega)
  rw [time,time,if_neg (by omega : j≠0)]
  split <;> omega

theorem prior (i : Nat) (l : i≤count n) : time n a b i≤Loop.span (setup n) := by
  rw [←contactTime n a b]
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Nat.le_refl _
  exact Nat.le_of_lt (increases n a b _ _ u (Or.inr (Nat.le_refl _)))

def simulation : Simulation CTS.next guarded detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    by_cases p : active a b
    · have u := Or.resolve_left h (by exact fun e => e p)
      have f : i=count n := by
        have z : ¬i<count n := fun l => (beforeMark n a b i l).2 m
        omega
      refine ⟨72,?_⟩
      rw [←run_add,f,contactTime]
      exact (ringing _ _ _ p).1
    obtain ⟨rfl,rfl⟩ := negative p
    exact False.elim ((continuing n i).2 m)
  advance := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have y : allowed n a b (i+1) := by
      rcases h with z|l
      · exact Or.inl z
      rcases Nat.eq_or_lt_of_le l with rfl|e
      · exact Or.inl (fun p => m ((marked n a b).mpr p))
      exact Or.inr e
    have u := increases n a b i (i+1) (by omega) y
    refine ⟨time n a b (i+1)-time n a b i,by omega,⟨n,a,b,i+1,y,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    intro j l z
    rw [←run_add] at z
    by_cases p : active a b
    · have g := prior n a b (i+1) (Or.resolve_left y (fun e => e p))
      exact (ringing (setup n) a b p).2 _ (by unfold report;omega) z
    obtain ⟨rfl,rfl⟩ := negative p
    exact forever (setup n) _ z

theorem begins : simulation.Rel (first (input n a b)) (encoding.row (input n a b)) :=
  ⟨n,a,b,0,Or.inr (Nat.zero_le _),rfl,by rw [initialTime,installed];rfl⟩

end Rule30.Copper.Duo
