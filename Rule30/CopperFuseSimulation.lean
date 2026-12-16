import Rule30.CopperFuseEncode

/-! The simulated event is a generated 0110 anywhere on the tape. Its
reporting delay includes the remaining writes up to the two-input read. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
open Queue.Binary (parse Move)
open Flag (Reads Contains shape decoded)
set_option maxRecDepth 4096
def time (n : Nat) (a b : Bool) (i : Nat) :=
  if i=0 then 0 else 128+stride n b*strobe n a b i

def Rel (s : CTS.Config program) (x : Row) :=
  ∃n a b i, (¬active a b ∨ i≤count n) ∧ s=current n a b i ∧
    x=run (start (setup n) a b) (time n a b i)

variable (n : Nat) (a b : Bool)

theorem initialTime : time n a b 0=0 := by simp [time]

theorem contactTime : time n a b (count n)=span (setup n) := by
  rw [time,if_neg (by unfold count stage;omega),timing]

theorem increases (i j : Nat) (l : i<j) (m : live program (input n a b) j) :
    time n a b i<time n a b j := by
  have e : strobe n a b i < strobe n a b j :=
    Queue.Binary.earlier (literalTable n a b) rfl m l
  have z := Nat.mul_lt_mul_of_pos_left e (positive n b)
  rw [time,time,if_neg (by omega : j≠0)]
  split <;> omega

theorem prior (i : Nat) (l : i≤count n) : time n a b i≤span (setup n) := by
  rw [←contactTime n a b]
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Nat.le_refl _
  exact Nat.le_of_lt (increases n a b _ _ u (fun j e => alive _ _ _ _ (by omega)))

def simulation : Simulation CTS.next detected detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have p := (outcome n a b).2.mp ⟨i,m⟩
    have u := prior n a b i (Or.resolve_left h (fun g => g p))
    refine ⟨report (setup n)-time n a b i,?_⟩
    rw [←run_add,Nat.add_sub_of_le (by unfold report;omega)]
    exact (ringing _ _ _ (thick n) p).1
  advance := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have y : ¬active a b ∨ i+1≤count n := by
      rcases h with z|l
      · exact Or.inl z
      rcases Nat.eq_or_lt_of_le l with rfl|e
      · exact Or.inl (fun p => m ((marked n a b).mpr p))
      exact Or.inr e
    have u := increases n a b i (i+1) (by omega) (lives n a b i h)
    refine ⟨time n a b (i+1)-time n a b i,by omega,⟨n,a,b,i+1,y,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    intro j l z
    rw [←run_add] at z
    by_cases p : active a b
    · have g := prior n a b (i+1) (Or.resolve_left y (fun e => e p))
      exact (ringing (setup n) a b (thick n) p).2 _ (by unfold report;omega) z
    obtain ⟨rfl,rfl⟩ := negative p
    exact forever (setup n) (thick n) _ z

theorem begins :
    simulation.Rel (CTS.initial program (input n a b)) (encoding.row (input n a b)) :=
  ⟨n,a,b,0,Or.inr (Nat.zero_le _),rfl,by rw [initialTime,installed];rfl⟩

end Rule30.Copper.Fuse
