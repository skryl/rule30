import Rule30.PentaTollSwiftBootSoloSyncZero

/-! With update q' = ¬q OR b the same three contacts transfer
one unit on every positive round. At a zero boundary the first
two lows alone reverse the two counters and add one unit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

structure Trace where
  pickup : Nat → Bool
  low : Nat → Bool
  high : Nat → Bool
  zero : Nat → Bool


def phase (x : Trace) : Nat → Bool
  | 0 => false
  | j+1 => !phase x j || x.pickup j

def Live (x : Trace) :=
  ∀j,x.low j=(!(x.pickup j)) ∧ x.high j=(phase x j && x.pickup j) ∧
    x.zero j=(!(phase x j) && !(x.pickup j))

theorem initial (x : Trace) : phase x 0=false := rfl
theorem next (x : Trace) (j : Nat) : phase x (j+1)=(!phase x j || x.pickup j) := rfl

def Starts (x : Trace) (j n : Nat) := FIFO.segment (x.pickup) j (n+1)=Down.word n

theorem empty (x : Trace) (j : Nat) : Starts x j 0 ↔ x.pickup j=false := by
  simp [Starts,FIFO.segment,Down.word]

theorem more (x : Trace) (j n : Nat) :
    Starts x j (n+1) ↔ x.pickup j=true ∧ Starts x (j+1) n := by
  rw [Starts,Down.cons,FIFO.segment,List.cons.injEq]
  rfl

def send (x : Trace) (j : Nat) := (if x.low j then [false] else []) ++
  (if x.high j then [true] else []) ++ (if x.zero j then [true] else [])
def alarm (x : Trace) (j : Nat) := x.zero j && x.low (j+1)
def pulses (x : Trace) (j : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => send x j++pulses x (j+1) k

variable {x : Trace} {j n : Nat}

theorem Live.output (h : Live x) (j : Nat) :
    send x j=if x.pickup j then (if phase x j then [true] else [])
      else if phase x j then [false] else [false,true] := by
  rw [send,(h j).1,(h j).2.1,(h j).2.2]
  cases x.pickup j <;> cases phase x j <;> rfl

theorem append (x : Trace) (j m n : Nat) :
    pulses x j (m+n)=pulses x j m++pulses x (j+m) n := by
  induction m generalizing j with
  | zero => simp [pulses]
  | succ m ih =>
    rw [Nat.succ_add,pulses,pulses,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

theorem fill (h : Live x) (g : Starts x j n) (t : phase x j=true) :
    pulses x j (n+1)=Down.word n ∧ phase x (j+(n+1))=false ∧
      ∀i,i≤n → x.zero (j+i)=false := by
  induction n generalizing j with
  | zero =>
    have a := (empty _ _).mp g
    refine ⟨?_,?_,?_⟩
    · rw [pulses,pulses,h.output,a,t];rfl
    · rw [next,t,a];rfl
    intro i l
    rw [show i=0 by omega,Nat.add_zero,(h j).2.2,t];rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := (more _ _ _).mp g
    have e : phase x (j+1)=true := by rw [next,a,Bool.or_true]
    obtain ⟨f,q,p⟩ := ih b e
    refine ⟨?_,?_,?_⟩
    · rw [pulses,h.output,a,t,f,Down.cons];rfl
    · rw [show j+(n+1+1)=j+1+(n+1) by omega];exact q
    intro i l
    cases i with
    | zero => rw [Nat.add_zero,(h j).2.2,t];rfl
    | succ i => rw [show j+(i+1)=j+1+i by omega];exact p _ (by omega)

theorem drop (h : Live x) (g : Starts x j (n+1)) (t : phase x j=false) :
    pulses x j (n+2)=Down.word n ∧ phase x (j+(n+2))=false ∧
      ∀i,i≤n+1 → x.zero (j+i)=false := by
  obtain ⟨a,b⟩ := (more _ _ _).mp g
  have e : phase x (j+1)=true := by rw [next,a,Bool.or_true]
  obtain ⟨f,q,p⟩ := fill h b e
  refine ⟨?_,?_,?_⟩
  · rw [pulses,h.output,a,t,f];rfl
  · rw [show j+(n+2)=j+1+(n+1) by omega];exact q
  intro i l
  cases i with
  | zero => rw [Nat.add_zero,(h j).2.2,a,Bool.not_true,Bool.and_false]
  | succ i => rw [show j+(i+1)=j+1+i by omega];exact p _ (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
