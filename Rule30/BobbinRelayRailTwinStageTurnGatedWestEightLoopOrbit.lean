import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopStep

/-! The loop occupies a single ordinary orbit. At every eighth tick
the entire western controller and eastern register are accounted for. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : Nat} (a : Control n) (q : Fin n)

def phase : Nat → Fin n
  | 0 => q
  | t+1 => a.next (phase t)

def trace : Nat → List Op
  | 0 => []
  | t+1 => trace t ++ [a.op (phase a q t)]

theorem length (t : Nat) : (trace a q t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [trace,ih]

theorem compute_end (cs : List Op) (c : Op) (w : Nat) :
    compute (cs++[c]) w=transfer c (compute cs w) := by
  induction cs generalizing w with
  | nil => rfl
  | cons d ds ih =>
    rw [List.cons_append,compute,compute]
    exact ih _

def boot (w : Nat) := launch a q (seed w)

theorem invariant (w t : Nat) :
    At a (phase a q t) (Rule30.run (boot a q w) (8*t)) (0-↑t) ∧
    East (Rule30.run (boot a q w) (8*t)) (0-↑t) (compute (trace a q t) w) := by
  induction t with
  | zero => exact ⟨place a q _,lands a q w⟩
  | succ t ih =>
    rw [Nat.mul_succ,Rule30.run_add,show (0:Int)-↑(t+1:Nat)=0-↑t-1 by omega,
      phase,trace,compute_end]
    exact ⟨rotate ih.1,move ih.1 ih.2⟩

theorem gate (w t : Nat) :
    Rule30.run (boot a q w) (8*(t+1)) (0-↑(t+1:Nat))=
      call (a.op (phase a q t)) (compute (trace a q t) w%256) := by
  have h := invariant a q w t
  rw [Nat.mul_succ,Rule30.run_add,show (0:Int)-↑(t+1:Nat)=0-↑t-1 by omega,
    pulse h.1,strip h.2]

theorem recover {m : Nat} (b : Control m) (r : Fin m) (u v t : Nat)
    (h : ∀i : Nat, Rule30.run (boot a q u) (8*t) (0-↑t+↑i)=
      Rule30.run (boot b r v) (8*t) (0-↑t+↑i)) :
    trace a q t=trace b r t ∧ u=v := by
  apply unroll ((length a q t).trans (length b r t).symm)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [←(invariant a q u t).2 i,←(invariant b r v t).2 i,h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
