import Rule30.DoubleTapeProbeSweepEvents

/-! A chronological plan. Each instruction spends an initial lead
of visits, reads one enlarged event date through the head, and
then has a nonnegative remaining delay. Only the program label and
the two widths persist to the following instruction. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

structure Plan (Q : Type) where
  pc : Q
  k : Nat
  l : Nat
  delay : Nat

variable {Q : Type} {s : Store}

def lead (s : Store) : Two.Instr Q → Nat
  | .incX _ => 2*capacity s+1
  | .incY _ => 2*capacity s+base s
  | .decX .. | .decY .. | .halt => 0

def route (pc : Q) (s : Store) (q : Nat) : Two.Instr Q → Plan Q
  | .incX n =>
    if lowZero s q then ⟨n,s.k+1,s.l,2*capacity s+1+insert s q⟩
    else ⟨n,s.k,s.l,2*capacity s+1+2*capacity s⟩
  | .incY n =>
    if highZero s q then ⟨n,s.k,s.l+1,2*capacity s+base s+extend s q⟩
    else ⟨n,s.k,s.l,2*capacity s+base s+2*capacity s⟩
  | .decX n z =>
    if lowZero s q then ⟨z,s.k,s.l,2*capacity s⟩
    else ⟨n,s.k,s.l,2*capacity s+(capacity s-1)⟩
  | .decY n z =>
    if highZero s q then ⟨z,s.k,s.l,2*capacity s⟩
    else ⟨n,s.k,s.l,2*capacity s+(capacity s-base s)⟩
  | .halt => ⟨pc,s.k,s.l,2*capacity s⟩

def issue (pc : Q) (s : Store) (i : Two.Instr Q) :=
  route pc s (measure s (advance s.mem (lead s i))) i

theorem issue.correct (a : Origin s.mem) (pc : Q) (i : Two.Instr Q) :
    issue pc s i=⟨branch pc s i,(Pass.command s i).k,(Pass.command s i).l,Pass.delay s i⟩ := by
  have u (b : Nat) : Origin (motion s true b) := by
    rw [←Pass.plain a.valid a.pin]
    exact a.after _
  cases i <;> rw [issue,lead,route,branch,Pass.command,Pass.delay]
  · rw [Pass.plain a.valid a.pin,measure.low (u _),measure.insert (u _),incX]
    split <;> rfl
  · rw [Pass.plain a.valid a.pin,measure.high (u _),measure.extend (u _),incY]
    split <;> rfl
  · rw [advance.zero,measure.low a,Pass.lower,isXZero]
    split <;> rfl
  · rw [advance.zero,measure.high a,Pass.upper,show put s s.mem=s from rfl]
    split <;> rfl
  rfl

theorem route.lower (pc : Q) (s : Store) (q : Nat) (i : Two.Instr Q) :
    lead s i+2*capacity s≤(route pc s q i).delay ∧
    (route pc s q i).k+(route pc s q i).l≤size s+1 := by
  have y : 2*capacity s≤extend s q := by unfold extend;split <;> omega
  have x : 2*capacity s≤insert s q := by unfold insert;omega
  cases i <;> simp only [lead,route,size]
  all_goals first | omega | (split <;> dsimp only <;> omega)

def overhead (s : Store) := radix (size s+1)*block (size s+1)
def duration (pc : Q) (s : Store) (i : Two.Instr Q) :=
  (issue pc s i).delay+overhead s

theorem room (pc : Q) (s : Store) (i : Two.Instr Q) :
    lead s i+span (size s+1)*radix (size s+1)≤duration pc s i := by
  have a : lead s i+2*capacity s≤(issue pc s i).delay :=
    (route.lower pc s _ i).1
  rw [duration,span,Nat.add_mul,Nat.one_mul,Nat.mul_comm (block _),←overhead]
  rw [radix.double,←show capacity s=radix (size s) from rfl]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
