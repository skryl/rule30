import Rule30.ForwardWavePeriod

/-!
Whenever a rightmost discrepancy occurs after 2^(k+1) ticks, at least one
of the next two rays has a literal trace of least period 2^(k+1).
This supplies a fixed word for the westward pulses, independent of the tape.
-/
namespace Rule30.ForwardWave
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data budget code launch)
open CTS (Program)
open Pulse (Word)

def trace (x : Row) (r : Int) (t : Nat) := frame x t r

theorem step (x : Row) (r : Int) (t : Nat) :
    trace x r (t+1)=(trace x r t ^^ (trace x (r+1) t || trace x (r+2) t)) := by
  simp only [trace,frame,run,Rule30.step,localRule]
  rw [show r+↑(t+1:Nat)-1=r+↑t by omega,
    show r+↑(t+1:Nat)+1=r+2+↑t by omega,show r+↑(t+1:Nat)=r+1+↑t by omega]

variable {x : Row} {r : Int} {H k : Nat}

theorem doubled (u : Repeat (trace x (r+1)) H) (v : Repeat (trace x (r+2)) H) :
    trace x r (H+H)=trace x r 0 := by
  have e (t : Nat) :
      (trace x r (t+H) ^^ trace x r t) = (trace x r H ^^ trace x r 0) := by
    induction t with
    | zero => rw [Nat.zero_add]
    | succ t ih =>
      rw [show t+1+H=t+H+1 by omega,step,step,u _,v _,←ih]
      cases trace x r (t+H) <;> cases trace x r t <;>
        cases trace x (r+1) t <;> cases trace x (r+2) t <;> rfl
  have z := e H
  cases b : trace x r H <;> simp [b] at z <;> exact z

theorem offbeat (g : Rightmost (frame x (2^(k+1))) x r) :
    ∃ i, (i=r+1 ∨ i=r+2) ∧ Least (trace x i) (2^(k+1)) := by
  have upper {i : Int} (u : r<i) : Repeat (trace x i) (2^(k+1)) :=
    fun t => (ForwardDelay.shifted g t).2 i u
  by_cases u : Repeat (trace x (r+1)) (2^k)
  · refine ⟨_,Or.inr rfl,dyadic (upper (by omega)) (fun v => g.1 ?_)⟩
    have z := doubled u v
    rw [←Nat.mul_two,←Nat.pow_succ] at z
    simpa only [trace,Ruler.origin] using z
  exact ⟨_,Or.inl rfl,dyadic (upper (by omega)) u⟩

def period (p : Program) := budget (data p).length 1

def anchor (p : Program) := (panel p).tap 0

theorem carrier (p : Program) :
    ∃ i, (i=anchor p+1 ∨ i=anchor p+2) ∧
      Least (trace ((panel p).stream 0) i) (period p) := by
  have z := (panel p).cell 0 0
  have h : Rightmost (frame ((panel p).stream 0) (period p)) ((panel p).stream 0) (anchor p) := by
    change Rightmost ((panel p).after ((panel p).stream 0) 1) _ _
    rw [(panel p).clock]
    exact z
  have e : period p=2^(((data p).length+2-3+4)+1) := by
    unfold period budget Tally.period HeadBoundary.power
    rw [Nat.mul_one,Nat.pow_succ 2 ((data p).length+2-3+4),Nat.pow_add]
    ac_rfl
  rw [e] at h ⊢
  exact offbeat h

def first (p : Program) := (panel p).distance 0

def offset (p : Program) := first p/2

theorem short (p : Program) : offset p<period p := by
  have h := (panel p).promptly 0
  rw [Nat.pow_zero] at h
  exact h

theorem timed (p : Program) (s : Nat) : (panel p).P*s=period p*s := by
  unfold period budget
  rw [Nat.mul_one]
  rfl

/-- One ray and one length-P word for every input, every tick. At a match a
scan can begin at the first possible stopping ray. The two candidate rays
are exactly the controls visible from there in the preceding row. -/
theorem source (p : Program) :
    ∃ i pattern, (i=anchor p+1 ∨ i=anchor p+2) ∧ pattern.length=period p ∧
      ∀ (w : Word) (t : Nat),
        detect (trace ((code p).row w) i) (period p) pattern t=true ↔
        ∃ n, t=period p*(n+1)+offset p := by
  obtain ⟨i,u,v⟩ := carrier p
  let f := trace ((panel p).stream 0) i
  refine ⟨i,word f (period p) (offset p),u,by simp [word],?_⟩
  intro w t
  have z : trace ((code p).row w) i=f := by
    funext n
    rw [Queue.encoded]
    change frame ((panel p).stream (launch 0 w)) n i=f n
    rw [show (panel p).stream (launch 0 w)=(panel p).after ((panel p).stream 0)
      (launch 0 w) by rw [(panel p).clock,Nat.zero_add],Queue.Panel.after,←Ruler.add,
      timed,Nat.add_comm]
    exact v.period.multiple _ _
  rw [z]
  exact v.matches (short p)

end Rule30.ForwardWave
