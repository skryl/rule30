import Rule30.CopperFlagEncode

/-! The simulation stops on the first read of 0110. The first report is
strictly before the later empty command. The long branch runs forever. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Loop (Setup)
open Queue.Binary (parse Move)
set_option maxRecDepth 4096
def time (n : Nat) (b : Bool) (i : Nat) :=
  if i=0 then 0 else 128+stride n*strobe n b i

def Rel (s : CTS.Config program) (x : Row) :=
  ∃n b i, (b=true ∨ i≤count n) ∧ s=current n b i ∧
    x=run (start (setup n) b) (time n b i)

variable (n : Nat) (b : Bool)

theorem initialTime : time n b 0=0 := by simp [time]

theorem contactTime : time n b (count n)=span (setup n) := by
  rw [time,if_neg (by unfold count stage;omega),timing]

theorem increases (i j : Nat) (l : i<j) (m : live program (input n b) j) :
    time n b i<time n b j := by
  have e : strobe n b i < strobe n b j :=
    Queue.Binary.earlier (literalTable n b) rfl m l
  have z := Nat.mul_lt_mul_of_pos_left e (positive n)
  rw [time,time,if_neg (by omega : j≠0)]
  split <;> omega

theorem prior (i : Nat) (l : i≤count n) : time n b i≤span (setup n) := by
  rw [←contactTime n b]
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Nat.le_refl _
  exact Nat.le_of_lt (increases n b _ _ u (fun j e => (clear n b _ e).1))

def simulation : Simulation CTS.next guarded detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    cases b with
    | true => exact False.elim ((liveLong _ _).2 (atFront m))
    | false =>
      have f : i=count n := by
        have z : ¬i<count n := fun l => (clear n false i l).2 m
        simp at h;omega
      refine ⟨72,?_⟩
      rw [←run_add,f,contactTime]
      exact (ringing (setup n)).1
  advance := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    have y : b=true ∨ i+1≤count n := by
      rcases h with z|l
      · exact Or.inl z
      rcases Nat.eq_or_lt_of_le l with rfl|e
      · cases b
        · exact False.elim (m (firstHead n))
        exact Or.inl rfl
      exact Or.inr e
    have u := increases n b i (i+1) (by omega) (lives n b i h)
    refine ⟨time n b (i+1)-time n b i,by omega,⟨n,b,i+1,y,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    intro j l z
    rw [←run_add] at z
    cases b
    · have g := prior n false (i+1) (by simp at y;exact y)
      exact (ringing (setup n)).2 _ (by unfold report;omega) z
    exact forever (setup n) _ z

theorem begins :
    simulation.Rel (CTS.initial program (input n b)) (encoding.row (input n b)) :=
  ⟨n,b,0,Or.inr (Nat.zero_le _),rfl,by rw [initialTime,installed];rfl⟩

theorem markedBeforeDrain : report (setup n)<time n false (stop n+2) := by
  have p : count n<stop n+2 := by unfold stop;omega
  have e : strobe n false (count n)<strobe n false (stop n+2) :=
    Queue.Binary.earlier (literalTable n false) rfl
      (show live program (input n false) (stop n+2) from notYet n) p
  rw [common] at e
  have g := Nat.mul_le_mul_left (stride n) (show epoch n+1≤strobe n false (stop n+2) from e)
  rw [Nat.mul_add,Nat.mul_one] at g
  have h := positive n
  have l : 128≤stride n := by unfold stride at *;omega
  rw [report,←sync,travel,time,if_neg (by omega)]
  omega

end Rule30.Copper.Flag
