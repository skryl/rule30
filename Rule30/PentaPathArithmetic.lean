import Rule30.PentaPathUniversal

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

open Observer (Hands clock row)

def digit (n : Nat) (s : Hands) := s.elapsed/2^(3*n)%8

theorem discloses (c p : CTS.Program) (w : Word) (n : Nat) :
    digit n (clock c p w n)=(body (line p w n)+1)%8 := by
  rw [digit,(Observer.ready ..).1,formula,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem bothFlags (c p : CTS.Program) (w : Word) (n k : Nat) :
    Observer.bit c p w n=decide (digit n (clock c p w n)=7) ∧
    Observer.alarm c p w n k=decide (digit n (clock c p w n)=1) := by
  rw [discloses]
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [Observer.actualHead,decide_eq_true_eq]
    cases line p w n with
    | nil => decide
    | cons b v => cases b <;> simp [body,Bool.toNat] <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [Observer.actual,decide_eq_true_eq]
  cases line p w n with
  | nil => decide
  | cons b v => cases b <;> simp [body,Bool.toNat] <;> omega

/-- No header, route, spacetime queries or simulated configuration list.
The arithmetic still carries the full contents of the current queue. -/
def counter (p : CTS.Program) (w : Word) : Nat → Hands
  | 0 => ⟨launch 0 w,limit 0 w⟩
  | n+1 =>
    let s := counter p w n
    Observer.advance p n s (decide (digit n s=7)) (decide (digit n s=1))

theorem replaceClock (c p : CTS.Program) (w : Word) (n : Nat) :
    counter p w n=clock c p w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,e⟩ := bothFlags c p w n 0
    rw [counter,ih]
    change Observer.advance p n (clock c p w n) _ _=_
    rw [←b,←e]
    rfl

theorem arithmeticOnly (c p : CTS.Program) (w : Word) (n k : Nat) :
    Observer.bit c p w n=decide (digit n (counter p w n)=7) ∧
    Observer.alarm c p w n k=decide (digit n (counter p w n)=1) := by
  rw [replaceClock c]
  exact bothFlags ..

theorem registerValue (p : CTS.Program) (w : Word) (n : Nat) :
    (counter p w n).elapsed/2^(3*n)=body (line p w n)+1 := by
  rw [replaceClock p,(Observer.ready ..).1,formula,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

private theorem injective {u v : Word} (h : body u=body v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp [body] at * <;> omega
  | cons b u ih =>
    cases v with
    | nil => simp [body] at h
    | cons a v =>
      rw [body,body] at h
      have : a=b := by cases a <;> cases b <;> simp [Bool.toNat] at * <;> omega
      subst a
      rw [ih (v:=v) (by omega)]

theorem containsQueue {v : Word} {p' : CTS.Program} :
    (counter p w n).elapsed=(counter p' v n).elapsed ↔ line p w n=line p' v n := by
  constructor
  · intro e
    have u := registerValue p w n
    rw [e,registerValue] at u
    exact injective (by omega)
  intro e
  rw [replaceClock p,replaceClock p',(Observer.ready ..).1,(Observer.ready ..).1,e]

end Rule30.Penta.Path
