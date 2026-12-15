import Rule30.DoubleTapeProbeMirrorGrow

/-! Arbitrarily many mixed directions, with no prescribed width
or stopping horizon. The widening passes also sample whether the
old register is zero. A zero debit preserves the register. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
set_option Elab.async false

def change (z : Memory) (k : Nat) (b : Bool) :=
  let y := grow z k
  if !b && test z k then y else step y (k+1) b

def update (b : Bool) (a : Nat) := if b then a+1 else a-1

def execute (z : Memory) (k : Nat) (cmd : Nat → Bool) : Nat → Memory
  | 0 => z
  | n+1 => change (execute z k cmd n) (k+n) (cmd n)

def answer (a : Nat) (cmd : Nat → Bool) : Nat → Nat
  | 0 => a
  | n+1 => update (cmd n) (answer a cmd n)

def start (a : Nat) := advance (init true) a

variable {z : Memory} {k a : Nat}

theorem Valid.update (h : Valid z) (k : Nat) (b : Bool) :
    Valid (Mirror.change z k b) ∧
    value (Mirror.change z k b) (k+1)=Mirror.update b (value z k) := by
  obtain ⟨v,_,w⟩ := h.grow k
  have r := v.step (k+1) b
  rw [w,radix.double] at r
  have g := value.lt z k
  have p := radix.min k
  rw [Mirror.change]
  split
  next e =>
    have q := Bool.and_eq_true_iff.mp e
    have l := (h.zero _).mp q.2
    refine ⟨v,?_⟩
    rw [w,l,Mirror.update,(show ∀ u : Bool, (!u)=true → u=false by decide) _ q.1]
    rfl
  next e =>
    refine ⟨r.1,?_⟩
    rw [r.2.2,move,Mirror.update]
    cases b
    · have t : value z k≠0 := fun u => e (by simp [(h.zero k).mpr u])
      simp [t]
    simp [show value z k+1≠radix k*2 by omega]

theorem Valid.run (h : Valid z) (k : Nat) (cmd : Nat → Bool) (n : Nat) :
    Valid (execute z k cmd n) ∧
    value (execute z k cmd n) (k+n)=answer (value z k) cmd n := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have q := ih.1.update (k+n) (cmd n)
    rw [ih.2] at q
    exact q

theorem init.test (b : Bool) (k : Nat) : Mirror.test (init b) k=true := by
  induction k with
  | zero => rw [Mirror.test,init.low];rfl
  | succ k ih =>
    have e : (init b).cells (tap (init b) k)=false := by
      apply (seed.edge fast b).2
      unfold tap ray
      omega
    rw [Mirror.test,ih,e]
    rfl

theorem start.valid (a : Nat) : Valid (start a) := (init.valid _).after _

theorem start.value (lt : a<radix k) : Mirror.value (start a) k=a := by
  rw [start,(init.valid true).back _ _ lt (init.test ..),init.pin]
  rfl

theorem mixed (lt : a<radix k) (cmd : Nat → Bool) (n : Nat) :
    let y := execute (start a) k cmd n
    Valid y ∧ value y (k+n)=answer a cmd n ∧
    (test y (k+n)=true ↔ answer a cmd n=0) := by
  have r := (start.valid a).run k cmd n
  rw [start.value lt] at r
  exact ⟨r.1,r.2,(r.1.zero _).trans (by rw [r.2])⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
