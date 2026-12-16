import Rule30.QueueDialLadderEncode

/-! A single local detector for every depth, with a live alternative.
The simulation uses 00 as an exact pre-halt certificate. Binary
execution continues through the last two deletions on the same row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
open Compass.Pulse (Word)
open Flare.Focus.Path (live successor)
open Square (machine)
set_option maxRecDepth 4096

def time (n : Nat) (b : Bool) (i : Nat) :=
  if i=0 then 0 else 128+stride n b*strobe n b i

def Rel (s : CTS.Config machine) (x : Row) :=
  ∃ n b i,(b=true ∨ i≤count n) ∧ s=state n b i ∧
    x=run (Copper.Flag.start (setup n) b) (time n b i)

variable (n : Nat) (b : Bool)

theorem contactTime : time n b (count n)=Copper.Flag.span (setup n) := by
  rw [time,if_neg (by unfold count;omega)]
  exact sync n b

theorem increases (i j : Nat) (l : i<j) (m : live machine (tape n b) j) :
    time n b i<time n b j := by
  have e : strobe n b i < strobe n b j := Binary.earlier (loaded n b) rfl m l
  have z := Nat.mul_lt_mul_of_pos_left e (positive n b)
  rw [time,time,if_neg (by omega : j≠0)]
  split <;> omega

theorem prior (i : Nat) (l : i≤count n) : time n b i≤Copper.Flag.span (setup n) := by
  rw [←contactTime n b]
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Nat.le_refl _
  exact Nat.le_of_lt (increases n b _ _ u
    (fun j e => lives n b j (Or.inr (by omega)) j (by omega)))

def simulation : Simulation CTS.next stop Copper.Flag.detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    cases b with
    | true => exact False.elim (avoid n true i (Or.inl rfl) m)
    | false =>
      have f : i=count n := by
        have z : ¬i<count n := fun l => avoid n false i (Or.inr l) m
        simp at h;omega
      refine ⟨72,?_⟩
      rw [←run_add,f,contactTime]
      exact (Copper.Flag.ringing (setup n)).1
  advance := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    have y : b=true ∨ i+1≤count n := by
      rcases h with z|l
      · exact Or.inl z
      rcases Nat.eq_or_lt_of_le l with rfl|e
      · cases b
        · exact False.elim (m (marked n))
        exact Or.inl rfl
      exact Or.inr e
    have u := increases n b i (i+1) (by omega) (lives n b i h)
    refine ⟨time n b (i+1)-time n b i,by omega,⟨n,b,i+1,y,?_,?_⟩,?_⟩
    · exact (successor (p:=machine) (w:=tape n b) (i:=i)).symm
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    intro j l z
    rw [←run_add] at z
    cases b
    · have g := prior n false (i+1) (by simp at y;exact y)
      exact (Copper.Flag.ringing (setup n)).2 _ (by unfold Copper.Flag.report;omega) z
    exact Copper.Flag.forever (setup n) _ z

theorem begins : simulation.Rel (start n b) (encoding.row (tape n b)) :=
  ⟨n,b,0,Or.inr (Nat.zero_le _),rfl,by rw [installed];rfl⟩

theorem firstReport :
    let x := encoding.row (tape n false)
    let t := time n false (count n)
    Copper.Flag.detector.fires (run x (t+72)) ∧
    ∀i<t+72, ¬Copper.Flag.detector.fires (run x i) := by
  dsimp only
  rw [installed,contactTime]
  exact Copper.Flag.ringing _

theorem beforeLast :
    time n false (count n)+72<time n false (count n+1) := by
  have l : live machine (tape n false) (count n+1) := lives _ _ _ (Or.inr (Nat.le_refl _))
  have h : strobe n false (count n)+1≤strobe n false (count n+1) :=
    Binary.earlier (loaded n false) rfl l (Nat.lt_succ_self _)
  have g := Nat.mul_le_mul_left (stride n false) h
  rw [Nat.mul_add,Nat.mul_one] at g
  have p := positive n false
  have m : 128≤stride n false := by unfold stride at *;omega
  rw [time,time,if_neg (by unfold count;omega),if_neg (by omega)]
  omega

theorem silent (t : Nat) :
    ¬Copper.Flag.detector.fires (run (encoding.row (tape n true)) t) := by
  rw [installed]
  exact Copper.Flag.forever _ t

theorem decision :
    Copper.Flag.detector.eventually (encoding.row (tape n b)) ↔
      Halts CTS.next CTS.halted (start n b) := by
  rw [installed,Copper.Flag.response,(source _ _).1]

theorem diagnostic (t : Nat) (l : t≤72) :
    let x := run (encoding.row (tape n b)) (time n b (count n))
    Copper.Flag.detector.fires (run (Copper.Flag.switched x) t) ↔ t=72 ∧ b=true := by
  dsimp only
  rw [installed,contactTime]
  exact Copper.Flag.retrigger _ _ _ l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
