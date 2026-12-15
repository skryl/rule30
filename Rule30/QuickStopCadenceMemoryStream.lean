import Rule30.QuickStopCadenceMemoryPulse

/-! Infinite command streams. No condition on the commands after selecting the terminal branch. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

abbrev Program := Nat → Command

/-- Read the physical row just before the pulse on tick ten. -/
def frame (p : Program) (x : Row) : Nat → Row
  | 0 => x
  | n+1 => result (p n) (frame p x n)

def history (p : Program) (x : Row) (t : Nat) :=
  run (frame p x (t/11)) (t%11)

def value (p : Program) (b : Bool) : Nat → Option Bool
  | 0 => some b
  | n+1 => (value p b n).bind (select (p n))

def trips (p : Program) (b : Bool) (n : Nat) :=
  value p b n≠none ∧ value p b (n+1)=none

variable {p : Program} {x : Row} {b d : Bool} {n t : Nat}

theorem observe (p : Program) (x : Row) (n : Nat) (u : t<11) :
    history p x (11*n+t)=run (frame p x n) t := by
  rw [history,show (11*n+t)/11=n by omega,show (11*n+t)%11=t by omega]

theorem start (p : Program) (x : Row) (n : Nat) :
    history p x (11*n)=frame p x n := by
  simpa [run] using observe p x n (t:=0) (by decide)

theorem stepAt (p : Program) (x : Row) (t : Nat) (i : Int) (l : i≤20) :
    history p x (t+1) i=step (history p x t) i := by
  rw [history,history]
  by_cases g : t%11=10
  · rw [show (t+1)/11=t/11+1 by omega,show (t+1)%11=0 by omega,g,run,frame,result]
    rw [step,step,write,write,write,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [show (t+1)/11=t/11 by omega,show (t+1)%11=t%11+1 by omega,run]

theorem retain (a : Loop x b) (u : value p b n=some d) :
    Loop (frame p x n) d := by
  induction n generalizing d with
  | zero => rw [value] at u;cases u;exact a
  | succ n ih =>
    rw [value] at u
    cases g : value p b n with
    | none => rw [g] at u;contradiction
    | some h =>
      rw [g] at u
      exact continueFrame (ih g) u

theorem reads (a : Loop x b) (u : value p b n=some d) :
    history p x (11*n+3) 3=false ∧ history p x (11*n+8) 3=true ∧
    history p x (11*n+3) 31=false ∧ history p x (11*n+8) 30=true ∧
    history p x (11*n+3) 27=d ∧ history p x (11*n+8) 27=d := by
  have g := retain a u
  rw [observe _ _ _ (by decide),observe _ _ _ (by decide),
    g.1.running.1 3,g.1.running.1 8]
  exact ⟨rfl,rfl,g.pins.1.1,g.pins.1.2,g.pins.2⟩

theorem clock (a : Loop x b) (u : value p b (t/11)≠none) :
    history p x t 3=idle t := by
  cases g : value p b (t/11) with
  | none => contradiction
  | some h =>
    rw [history,(retain a g).1.running.1,idle,idle,Nat.mod_mod]

theorem launch (a : Loop x b) (u : trips p b n) :
    Primed (frame p x (n+1)) ∧ delay (frame p x (n+1))=2 := by
  obtain ⟨v,l⟩ := u
  rw [value] at l
  cases g : value p b n with
  | none => contradiction
  | some d =>
    rw [g] at l
    change select (p n) d=none at l
    have r := retain a g
    refine ⟨west r.1 (p n),?_⟩
    have h := tested r (p n)
    rw [l,judges] at h
    rw [frame,delay,(output _ _ r.1).read (by decide)]
    exact of_decide_eq_true h

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
