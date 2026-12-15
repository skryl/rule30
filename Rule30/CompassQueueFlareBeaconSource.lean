import Rule30.CompassQueueFlareBeaconClock

/-! After two original commands the tape is either 11 or 1.
The next step consumes the first generated one and writes k
zeros. It leaves the second generated one exposed precisely
when the original second symbol was a one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Pulse (Word)
open Focus.Path (state elapsed)
open Focus (cfg)
open CTS (Config initial next halted)

variable (k : Nat) (b : Bool)

def out := if b then true::zeros k else zeros k
def count := if b then 3529+4096*Queue.body (zeros k) else 473+512*Queue.body (zeros k)

theorem wrote : (state (program k) (input b) 1).tape=[b,true] := by rfl

theorem second : (state (program k) (input b) 2).tape=if b then [true,true] else [true] := by
  cases b <;> rfl

theorem third : state (program k) (input b) 3=cfg (program k) 9 (out k b) := by
  cases b <;> rfl

theorem path : Couple.Path (target k) (input b) 3 := by
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro e;cases e),fun h => (by decide : (0:Nat)≠3) (congrArg Fin.val h.1)⟩
  · exact ⟨(by intro e;cases e),fun h => (by decide : (1:Nat)≠3) (congrArg Fin.val h.1)⟩
  refine ⟨?_,fun h => (by decide : (2:Nat)≠3) (congrArg Fin.val h.1)⟩
  change (state (program k) (input b) 2).tape≠[]
  rw [second]
  split <;> simp

theorem qualifies : (target k).marked (state (program k) (input b) 3) ↔ b=true := by
  rw [third]
  change _ ∧ (out k b).head?=some true ↔ b=true
  cases b
  · cases k <;> simp [out,zeros,List.replicate_succ]
  exact iff_of_true ⟨rfl,rfl⟩ rfl

theorem runOff {c : Config (program k)} (h : true∉c.tape) :
    ¬Halts next (target k).marked c := by
  rintro ⟨i,g⟩
  induction i generalizing c with
  | zero =>
    rcases c with ⟨a,u⟩
    cases u with
    | nil => cases g.2
    | cons b w =>
      have e : b=true := Option.some.inj g.2
      exact h (by simp [e])
  | succ i ih =>
    rw [iterateSource] at g
    apply ih _ g
    rcases c with ⟨a,u⟩
    cases u with
    | nil => simp [next]
    | cons x v => cases x <;> simp [next] at h ⊢ <;> exact h

theorem source : Halts next (target k).marked (CTS.initial (program k) (input b)) ↔ b=true := by
  refine ⟨?_,fun h => ⟨3,(qualifies k b).mpr h⟩⟩
  rintro ⟨i,h⟩
  by_cases l : i<3
  · exact False.elim ((path k b i l).2 h)
  cases b
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤i by omega)
    rw [Focus.Path.plus] at h
    change (target k).marked (iterateSource next (state (program k) (input false) 3) j) at h
    rw [third] at h
    exact False.elim (runOff k (c:=cfg (program k) 9 (out k false))
      (by simp [out,cfg,zeros]) ⟨j,h⟩)
  rfl

theorem age : launch 0 (input b)+count k b=launch 9 (out k b) := by
  cases b
  · rw [show launch 0 (input false)=39 from rfl,formula]
    change 39+(473+512*Queue.body (zeros k))=512*(Queue.body (zeros k)+1)
    omega
  rw [show launch 0 (input true)=55 from rfl,formula,out,if_pos rfl,Queue.body]
  change 55+(3529+4096*Queue.body (zeros k))=512*(4+2*1+8*Queue.body (zeros k)+1)
  omega

theorem duration : elapsed (program k) (input b) 3=count k b := by
  rw [elapsed,third]
  change launch 9 (out k b)-launch 0 (input b)=_
  rw [←age,Nat.add_sub_cancel_left]

theorem scheduled : 2*count k true=ticks k := by
  rw [count,if_pos rfl,ticks];omega

theorem short : 2*count k false<ticks k := by
  rw [count,if_neg (by decide),ticks];omega

theorem later : ticks k<ticks (k+1) := by
  rw [ticks,ticks,zeros,zeros,List.replicate_succ,Queue.body];omega

theorem delay (n : Nat) : n<ticks n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lt_of_le_of_lt ih (later n)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
