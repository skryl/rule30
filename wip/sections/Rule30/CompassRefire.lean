import Rule30.CompassReload

/-!
Each run ends before the next command. The physical input at one
checkpoint is the old input at the next, with a controlled XOR
applied. With all switches open one may request any finite sequence
of register values and repeat it indefinitely.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon.Train.Reload
open Ruler

theorem budget (p : List Stage) : cost p≤2*width p := by
  induction p with
  | nil => decide
  | cons o p ih =>
    obtain ⟨t,w⟩ := Cargo.duration.eq (depth p)
    unfold Cargo.travel at t
    have h : ticks p≤2*jump p := by unfold ticks jump Cargo.span;omega
    rw [cost,width.cons]
    omega

theorem before (p : List Stage) (k : Nat) : cost p<checkpoint p k 0 := by
  have h := Nat.lt_two_pow_self (n:=taps k+margin p)
  have v := budget p
  rw [checkpoint,Rule30.Pulse.time,Rule30.Pulse.delay]
  unfold margin at *
  omega

theorem gap (p : List Stage) (k n : Nat) :
    checkpoint p k n+cost p<checkpoint p k (n+1) := by
  have u := budget p
  have w : cost p<Rule30.Pulse.delay (2*checkpoint p k n) (margin p) := by
    have h := Nat.lt_two_pow_self (n:=2*checkpoint p k n+margin p)
    unfold Rule30.Pulse.delay
    unfold margin at *
    omega
  exact Nat.add_lt_add_left w _

theorem separated (p : List Stage) (k N i n : Nat) :
    visit p k N i n+cost p<visit p k N i (n+1) := by
  have e := gap p k n
  unfold visit
  omega

theorem boundary (p : List Stage) (k N i n : Nat) (h : n<N) :
    visit p k N i n+cost p<visit p k N (i+1) 0 := by
  have e := gap p k n
  have a : checkpoint p k (n+1)≤checkpoint p k N := Rule30.Pulse.mono _ _ h
  have b : checkpoint p k N<period p k N := by
    have q := Nat.lt_two_pow_self (n:=high p k N+margin p)
    unfold period Rule30.Pulse.delay
    unfold high at *
    omega
  unfold visit
  rw [Nat.mul_succ]
  omega

theorem recurrence (p : List Stage) (b : Bool) {k N n : Nat} (c : Fin k → Bool)
    (d : Nat → Bool) (h : n+1<N) (i : Nat) :
    let x := seed p b c d N
    frame x (visit p k N i (n+1)) 0=
      (frame x (visit p k N i n) 0 ^^ (Rule30.Pulse.enabled c && d (n+1))) := by
  dsimp only
  rw [(ready p b c d h i).1,(ready p b c d (n:=n) (N:=N) (by omega) i).1,
    live,live,Rule30.Pulse.parity]
  cases b <;> cases Rule30.Pulse.enabled c <;>
    cases Rule30.Pulse.parity d (n+1) <;> cases d (n+1) <;> rfl

def difference (b : Bool) (v : Nat → Bool) : Nat → Bool
  | 0 => b ^^ v 0
  | n+1 => v n ^^ v (n+1)

theorem difference.correct (b : Bool) (v : Nat → Bool) (n : Nat) :
    Rule30.Pulse.parity (difference b v) (n+1)=(b ^^ v n) := by
  induction n with
  | zero => simp [difference,Rule30.Pulse.parity]
  | succ n ih => rw [Rule30.Pulse.parity,difference,ih];simp [Bool.xor_assoc]

def openAll (k : Nat) : Fin k → Bool := fun _ => false

theorem requested (p : List Stage) (b : Bool) (v : Nat → Bool) (k : Nat)
    {N n : Nat} (h : n<N) (i : Nat) :
    let x := seed p b (openAll k) (difference b v) N
    let t := visit p k N i n
    frame x t 0=v n ∧ Loaded (frame x t) p ∧
      run x (t+cost p) (↑(t+cost p:Nat)-↑(width p))=value p (v n) := by
  have f : live b (openAll k) (difference b v) n=v n := by
    simp [live,Rule30.Pulse.enabled,openAll,difference.correct]
  obtain ⟨v0,a⟩ := ready p b (openAll k) (difference b v) h i
  exact ⟨v0.trans f,a,(runAll _ _ _ _ h i).trans (congrArg (value p) f)⟩

end Rule30.Rotor.Front.Pair.Compass.Ribbon.Train.Reload
