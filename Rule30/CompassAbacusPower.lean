import Rule30.CompassAbacusTarget
import Rule30.ForwardTandemRead

/-!
At a genuine command opening, a power of eight means a singleton
one, without any assumption about the program. In this compiled
family the next empty launch is at exactly that strobe.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

open Queue (body launch)
open ForwardTandem (opening)

theorem noTail (w : Word) : body w=0 ↔ w=[] := by
  cases w with
  | nil => simp [body]
  | cons b w => simp [body]

theorem digitPower (w : Word) (m : Nat) :
    body w+2=8^m ↔ w=[true] ∧ m=1 := by
  constructor
  · intro e
    cases m with
    | zero => rw [Nat.pow_zero] at e;omega
    | succ m =>
      rw [Nat.pow_succ] at e
      cases w with
      | nil => rw [body] at e;omega
      | cons b w =>
        cases b
        · simp [body,Bool.toNat] at e;omega
        simp [body,Bool.toNat] at e
        cases m with
        | zero =>
          rw [Nat.pow_zero] at e
          exact ⟨by rw [(noTail w).mp (by omega)],rfl⟩
        | succ m =>
          have := Queue.twice w
          rw [Nat.pow_succ] at e
          omega
  rintro ⟨rfl,rfl⟩
  rfl

theorem atHead (n : Nat) (w : Word) : opening n w=8^n*(body w+2) := by
  rw [opening,Queue.formula,Nat.mul_succ (8^n) (body w+1),
    Nat.pow_mul,show 2^3=8 by rfl]

theorem signature (n m : Nat) (w : Word) :
    opening n w=8^m ↔ w=[true] ∧ m=n+1 := by
  rw [atHead]
  constructor
  · intro e
    have l : n≤m := (Nat.pow_le_pow_iff_right (by decide : 1<8)).mp
      (e ▸ (Nat.le_mul_of_pos_right (8^n) (by omega : 0<body w+2)))
    have g : body w+2=8^(m-n) := by
      apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<8) : 0<8^n)
      rw [e,←Nat.pow_add,Nat.add_sub_of_le l]
    obtain ⟨h,k⟩ := (digitPower ..).mp g
    exact ⟨h,by omega⟩
  rintro ⟨rfl,rfl⟩
  rw [Nat.pow_succ]
  rfl

def clock (p : Program) (s : State) (n : Nat) := opening n (trace p s n).tape

def origin (p : Program) (s : State) := launch 0 (input p s)

theorem power (p : Program) (s : State) (n m : Nat) :
    clock p s n=8^m ↔ Segment (initial p s) (terminal p) n ∧ m=n+1 := by
  rw [clock,signature]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨identify p s n (.inr g),rfl⟩
  rintro ⟨g,rfl⟩
  rw [trace,g.reach]
  exact ⟨rfl,rfl⟩

theorem coincidence (p : Program) (s : State) (n : Nat)
    (g : Segment (initial p s) (terminal p) n) :
    clock p s n=launch (3*(n+1)) (trace p s (n+1)).tape ∧
      clock p s n=8^(n+1) ∧ period p ∣ n+1 := by
  have f := (power p s n (n+1)).mpr ⟨g,rfl⟩
  refine ⟨?_,f,normalized p s n g⟩
  rw [f,trace,walkAdd,g.reach,show walk (terminal p) 1=empty p from exhaust p]
  change _=launch _ []
  rw [Queue.vacant,Nat.pow_mul]

theorem powerHalt (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔ ∃ n m, clock p s n=8^m := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := fromStop p s h
    exact ⟨n,n+1,(power ..).mpr ⟨g,rfl⟩⟩
  rintro ⟨n,m,f⟩
  exact (singleton p s).mpr ⟨n,((signature ..).mp f).1⟩

end Rule30.Rotor.Front.Pair.Compass.Abacus
