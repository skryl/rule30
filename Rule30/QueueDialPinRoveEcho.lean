import Rule30.QueueDialPinGate

/-! Find the rightmost one behind the eastern edge. Its bit eight front laps later detects exhaustion, and after twelve laps it gives the live head. The rank is a proof witness only. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def launch (j : Nat) (v : Word) := 2^j*(body v+8)

def level (j : Nat) : Word → Nat
  | [] => j+3
  | false::_ => j+2
  | true::_ => j+1

def line (j : Nat) (v : Word) := clock.tap (level j v)

theorem bracket (j : Nat) (v : Word) : j<level j v ∧ level j v≤j+3 := by
  cases v with
  | nil => simp [level]
  | cons b v => cases b <;> simp [level] <;> omega

theorem factor (j : Nat) (v : Word) : ∃k,launch j v=2^(level j v)*(2*k+1) := by
  cases v with
  | nil =>
    exact ⟨0,by rw [level,launch,body,Nat.pow_add];simp⟩
  | cons b u =>
    cases b
    · refine ⟨1+body u,?_⟩
      rw [level,launch,body,Nat.pow_add,Nat.mul_assoc]
      congr 1;simp;omega
    refine ⟨3+2*body u,?_⟩
    rw [level,launch,body,Nat.pow_add,Nat.mul_assoc]
    congr 1;simp;omega

theorem found (j : Nat) (v : Word) :
    Rightmost (frame single (launch j v)) single (line j v) := by
  obtain ⟨k,m⟩ := factor j v
  rw [line,m]
  constructor
  · rw [visible,decide_eq_true (by omega)]
    exact (show true≠clock.x (clock.tap (level j v)) by rw [(base _).2];decide)
  have h := clock.periodic 0 (level j v) (2*k+1)
  rw [Nat.zero_add,clock.zero,Clock.row,show clock.P=1 from rfl,Nat.one_mul] at h
  exact h

theorem waits (j : Nat) (v : Word) (a k : Nat)
    (g : 2^j*a=2^(level j v)*k) :
    frame single (launch j v+2^j*a) (line j v)=decide (k%2=0) := by
  obtain ⟨u,m⟩ := factor j v
  rw [line,m,g,←Nat.mul_add,visible]
  congr 1
  apply propext
  omega

theorem stopped (j : Nat) (v : Word) :
    frame single (launch j v+2^j*8) (line j v)=false ↔ v=[] := by
  cases v with
  | nil =>
    rw [waits _ _ _ 1 (by rw [level,Nat.pow_add];simp)]
    simp
  | cons b v =>
    cases b
    · rw [waits _ _ _ 2 (by rw [level,Nat.pow_add,Nat.mul_assoc])]
      simp
    rw [waits _ _ _ 4 (by rw [level,Nat.pow_add,Nat.mul_assoc])]
    simp

theorem data (j : Nat) (b : Bool) (v : Word) :
    frame single (launch j (b::v)+2^j*12) (line j (b::v))=b := by
  cases b
  · exact waits _ _ _ 3 (by rw [level,Nat.pow_add,Nat.mul_assoc])
  exact waits _ _ _ 6 (by rw [level,Nat.pow_add,Nat.mul_assoc])

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
