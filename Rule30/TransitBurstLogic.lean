import Rule30.WatchHeadCarry

/-!
A controller with two alternating physical phases and four writable bits.
The last bit V is the active-low parity of an unbounded register. A rising
write to V orders a carry on the rest of the register. The four possible
rising inputs give four different gaps to the next falling write.
-/
namespace Rule30.Transit.Burst

structure Port where
  s : Bool
  d : Bool
  e : Bool
  q : Bool
  v : Bool
deriving DecidableEq

namespace Port

def command (p : Port) := p.d && (p.e == p.q)
def carry (p : Port) := p.command && !p.v

def step (p : Port) : Port where
  s := !p.s
  d := p.d ^^ p.s
  e := p.e ^^ !p.d
  q := p.q ^^ (!p.s && (p.d == p.e))
  v := p.v ^^ p.command

def after (p : Port) : Nat → Port
  | 0 => p
  | n+1 => (p.after n).step

def seek (p : Port) : Nat → Nat
  | 0 => 0
  | n+1 => if p.carry then 0 else p.step.seek n+1

def wait (p : Port) := p.seek 7
def anchor (p : Port) := p.after p.wait

/-- Number of visits from a rising command until the next command. -/
def gap (p : Port) := if p.s then (if p.e then 3 else 7) else (if p.e then 5 else 1)

variable (p : Port)

theorem add (n m : Nat) : p.after (n+m)=(p.after n).after m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,after,ih];rfl

private theorem cycle : ∀ s d e q v : Bool,
    let b : Port := ⟨s,d,e,q,v⟩
    b.after 8=b ∧ b.wait<8 ∧ b.anchor.carry=true ∧
    (b.wait=0 ↔ b.carry=true) ∧ b.step.anchor=b.anchor ∧
    b.step.wait+1=b.wait+8*b.carry.toNat := by decide +kernel

theorem period : p.after 8=p := (cycle p.s p.d p.e p.q p.v).1
theorem early : p.wait<8 := (cycle p.s p.d p.e p.q p.v).2.1
theorem rising : p.anchor.carry=true := (cycle p.s p.d p.e p.q p.v).2.2.1
theorem now : p.wait=0 ↔ p.carry=true := (cycle p.s p.d p.e p.q p.v).2.2.2.1
theorem keep : p.step.anchor=p.anchor := (cycle p.s p.d p.e p.q p.v).2.2.2.2.1
theorem time : p.step.wait+1=p.wait+8*p.carry.toNat :=
  (cycle p.s p.d p.e p.q p.v).2.2.2.2.2

theorem back : p.anchor.after (8-p.wait)=p := by
  rw [anchor,← add,Nat.add_sub_of_le (Nat.le_of_lt p.early),period]

theorem this (h : p.carry=true) : p.anchor=p := by rw [anchor,p.now.mpr h,after]

theorem shape (h : p.carry=true) : p=⟨p.s,true,p.e,p.e,false⟩ := by
  have u : ∀ s d e q v : Bool, (Port.mk s d e q v).carry=true →
      Port.mk s d e q v=⟨s,true,e,e,false⟩ := by decide +kernel
  exact u p.s p.d p.e p.q p.v h

/-- Over eight visits the command rises once and falls once. -/
theorem pattern (h : p.carry=true) {n : Nat} (hn : n<8) :
    ((p.after n).command=true ↔ n=0 ∨ n=p.gap) ∧
    ((p.after n).carry=true ↔ n=0) := by
  have u : ∀ s e : Bool, ∀ i : Fin 8,
      let b : Port := ⟨s,true,e,e,false⟩
      ((b.after i.val).command=true ↔ i.val=0 ∨ i.val=b.gap) ∧
      ((b.after i.val).carry=true ↔ i.val=0) := by decide +kernel
  rw [p.shape h]
  exact u p.s p.e ⟨n,hn⟩

end Port

structure State where
  p : Port
  high : Nat
deriving DecidableEq

namespace State

def register (x : State) := 2*x.high+(!x.p.v).toNat
def step (x : State) : State := ⟨x.p.step,x.high+x.p.carry.toNat⟩
def iter (x : State) : Nat → State
  | 0 => x
  | n+1 => (x.iter n).step

def input (s d e q : Bool) (n : Nat) : State := ⟨⟨s,d,e,q,decide (n%2=0)⟩,n/2⟩

theorem loaded (s d e q : Bool) (n : Nat) : (input s d e q n).register=n := by
  by_cases h : n%2=0
  · simp [input,register,h];omega
  simp [input,register,h];omega

variable (x : State)

theorem update : x.step.register=x.register+x.p.command.toNat := by
  simp only [step,register,Port.step,Port.carry]
  cases x.p.command <;> cases x.p.v <;> simp <;> omega

theorem port (n : Nat) : (x.iter n).p=x.p.after n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,step,Port.after,← ih]

theorem turn : x.iter 8=⟨x.p,x.high+1⟩ := by
  have e (n : Nat) :
      (x.iter n).p.wait+n+8*x.high=x.p.wait+8*(x.iter n).high := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have t := (x.iter n).p.time
      simp only [iter,step]
      omega
  have a := e 8
  rw [port,Port.period] at a
  have b := x.port 8
  rw [Port.period] at b
  have d : (x.iter 8).high=x.high+1 := by omega
  rw [← b,← d]

end State
end Rule30.Transit.Burst
