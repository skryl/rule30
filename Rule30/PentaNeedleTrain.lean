import Rule30.PentaNeedleRun
import Rule30.WatchHeadClock

/-! A Train gives all the binary clock ranks directly. A single
initial phase, chosen using only the input, installs the tape. -/
namespace Rule30.Penta.Needle
open HiddenTile.Ivy.Fifo (Word line)
open HeadContact (Train)
set_option Elab.async false
variable (e : Train) (w : Word)

def view (x : Row) (u : Nat) (shift : Int) : View := fun t i =>
  run x (u+e.period*t) (e.ray i+↑(u+e.period*t)+shift)

def table (s : Nat) : View := fun t i => e.phase (s+t) (e.ray i)

theorem see (s : Nat) : view e (e.phase s) 0 0=table e s := by
  funext t i
  rw [view,table,HeadContact.Train.phase,HeadContact.Train.phase,Nat.mul_add,Ruler.add,
    Nat.zero_add,Int.add_zero]
  rfl

theorem repeats (s i t : Nat) (d : 2^(i+1) ∣ t) :
    e.phase (s+t) (e.ray i)=e.phase s (e.ray i) := by
  obtain ⟨n,rfl⟩ := d
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,
      e.carry,e.carry,Bool.not_not]
    simpa only [Nat.pow_succ,Nat.mul_two] using ih

theorem counts (s n : Nat) : Counts (table e s) n := by
  intro i _ t d
  simp only [table,Nat.add_zero,←Nat.add_assoc,e.carry]
  exact ⟨repeats e s i t d,congrArg (!·) (repeats e s i t d)⟩

def fit : Nat → Nat
  | 0 => 0
  | i+1 =>
    let s := fit i
    if e.phase s (e.ray i)=w.getD i false then s else s+2^i

theorem fitted (k : Nat) :
    fit e w k<2^k ∧ ∀ i<k,e.phase (fit e w k) (e.ray i)=w.getD i false := by
  induction k with
  | zero => simp [fit]
  | succ k ih =>
    rw [fit,Nat.pow_succ]
    split
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
      · exact h
      exact ih.2 _ b
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
      · rw [e.carry]
        exact (Bool.eq_not_of_ne (Ne.symm h)).symm
      rw [repeats e _ _ _ (Nat.pow_dvd_pow 2 b),ih.2 _ b]

def seed := e.phase (fit e w w.length)
def installed := view e (seed e w) 0 0

theorem calibrated : Loaded (installed e w) w := by
  rw [installed,seed,see]
  intro i l
  rw [table,Nat.add_zero,(fitted e w w.length).2 _ l,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l]
  rfl

theorem available (n : Nat) : Counts (installed e w) n := by
  rw [installed,seed,see]
  exact counts e _ n

theorem reads (p : CTS.Program) (k : Nat) (l : line p w k≠[]) :
    head (installed e w) k (walk p (installed e w) w.length k)=(line p w k).head?.getD false :=
  physical (calibrated e w) (available e w _) l

end Rule30.Penta.Needle
