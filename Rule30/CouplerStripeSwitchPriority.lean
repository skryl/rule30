import Rule30.CouplerStripeSwitchLanes

/-! The first nonempty pair selects the first failure of the
seven-tick return. Its location is unbounded, and the governing
expression is independent of everything farther east. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def mark (a : Lane) (n : Nat) : Int := offset n+(if a n then 57 else 237)

variable {a b : Lane} {n t : Nat}

theorem pairAnswer (q r : Bool) (e : q=true ∨ r=true) :
    (pair q r).answer=true ∧ (pair q r).output=(if q then 57 else 237) := by
  decide +revert +kernel

theorem restore {x : Row} {j : Int} (v : Break (focus x n) j t) :
    Break x (offset n+j) t := by
  constructor
  · intro i l
    have e := v.1 (i-offset n) (by omega)
    rwa [translated,translated,show offset n+(i-offset n)=i by omega] at e
  have g := v.2
  rwa [translated,translated] at g

theorem earliest (h : Empty a b n) (o : Occupied a b n) (l : 1900≤t) :
    Break (entries a b) (mark a n) t := by
  have p := pairAnswer (a n) (b n) o
  have w := restore ((selected h.ready l).mpr p.1)
  rw [p.2] at w
  unfold mark
  cases e : a n <;> rw [e] at w <;> exact w

theorem waiting (a b : Lane) (t : Nat) (i : Int) (l : i<0) :
    ray (entries a b) (t+7) i=ray (entries a b) t i := by
  have h : Carrier.Agree (-1) (entries a b) background :=
    fun j g => by rw [entries,if_pos (by omega)]
  rw [h.after _ i (by omega),h.after _ i (by omega),evolves,evolves,later]

def report (x : Row) (t : Nat) :=
  7≤t ∧ Rule30.run x (t-7) (-1900)≠Rule30.run x t (-1907)

theorem reportAt (x : Row) (t : Nat) :
    report x (t+7) ↔ ray x (t+7) (↑t-1900)≠ray x t (↑t-1900) := by
  rw [report,Nat.add_sub_cancel,ray,ray,
    show (↑t:Int)-1900-↑(t+7:Nat)= -1907 by omega,
    show (↑t:Int)-1900-↑t= -1900 by omega]
  exact ⟨fun p => Ne.symm p.2,fun p => ⟨by omega,Ne.symm p⟩⟩

def date (a : Lane) (n : Nat) := 980*n+if a n then 1964 else 2144

def Earliest (x : Row) (t : Nat) := report x t ∧ ∀u,u<t → ¬report x u

theorem location (a : Lane) (n : Nat) :
    1907≤date a n ∧ (↑(date a n):Int)-1907=mark a n := by
  unfold date mark offset
  split <;> constructor <;> omega

theorem detected (h : Empty a b n) (o : Occupied a b n) :
    Earliest (entries a b) (date a n) := by
  obtain ⟨v,r⟩ := location a n
  constructor
  · rw [show date a n=date a n-7+7 by omega,reportAt,
      show (↑(date a n-7:Nat):Int)-1900=mark a n by omega]
    exact (earliest h o (by omega : 1900≤date a n-7)).2
  intro u p f
  have g := f.1
  rw [show u=u-7+7 by omega,reportAt] at f
  rcases Nat.lt_or_ge (u-7) 1900 with l|l
  · exact f (waiting _ _ _ _ (by omega))
  exact f ((earliest h o l).1 _ (by omega))

end Rule30.WriteChain.Switch
