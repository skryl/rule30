import Rule30.ComplexityShieldFrame
import Rule30.ComplexityDriftMachine

/-!
Give each active sensor its own clock shield. At a slot boundary we
recover the live counter, the control bit and the entire unused tape.
The shield size depends only on the slot index and the fixed schedule.
-/
namespace Rule30.Complexity.Sweep.Drift.Isolated
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {j i : Nat}
variable (g : Sensor) (r : Schedule α n) (d : Nat) (v : α → Bool)

/-- Elapsed time measured in periods of twelve ticks. -/
def age : Nat → Nat
  | 0 => 0
  | t+1 => 10*(d+age t)+303*r.length

def plate (t : Nat) := g.width+168*(d+age r d t)

def cut : Nat → Nat
  | 0 => 16
  | t+1 => cut t+plate g r d t+5308*r.length

theorem safe (t : Nat) : 2≤cut g r d t := by
  induction t with
  | zero => rw [cut];decide
  | succ t ih => rw [cut]; omega

def plan : Nat → List (Slot α n) → Tape → Tape
  | _,[],s => s
  | t,a::p,s => g.pack (Shield.barrier (d+age r d t)
      (Flow.load (input v) (r.issue t a) (plan (t+1) p s)))

theorem run (b : g.Works r) (density : g.ticks=12*d)
    (p : List (Slot α n)) (t : Nat) (hi : i<slots n)
    (h : Running (steps x (12*age r d t)) (cut g r d t) (r.p t i) false)
    (z : drop (steps x (12*age r d t)) (cut g r d t)=plan g r d v t p s) :
    Running (steps x (12*age r d (t+p.length))) (cut g r d (t+p.length))
      (r.p (t+p.length) (walk v p i)) false ∧
    drop (steps x (12*age r d (t+p.length))) (cut g r d (t+p.length))=s := by
  induction p generalizing i t with
  | nil => exact ⟨h,z⟩
  | cons a p ih =>
    rw [plan] at z
    have hj := safe g r d t
    obtain ⟨u,w⟩ := b t i hi hj h z
    obtain ⟨c,f⟩ := Shield.repair (d+age r d t) (by omega) u w
    obtain ⟨l,e⟩ := r.moves t a v i hi
    have y := Flow.execute (input v) (r.issue t a) ⟨r.out t i,decide (r.p t i=0)⟩
      (by omega) c f l
    rw [r.size,e,←steps_add,←steps_add,←steps_add,density,
      show 12*age r d t+(12*d+(108*(d+age r d t)+3636*r.length))=12*age r d (t+1)
        by rw [age]; omega,
      show cut g r d t+g.width+168*(d+age r d t)+5308*r.length=cut g r d (t+1)
        by rw [cut,plate]; omega] at y
    rw [walk,List.length_cons,show t+(p.length+1)=t+1+p.length by omega]
    exact ih (t+1) (stays v a i hi) y.1 y.2

theorem periods (t : Nat) :
    9*age r d t+(10*d+303*r.length)=(10*d+303*r.length)*10^t := by
  induction t with
  | zero => simp [age]
  | succ t ih => rw [age,Nat.pow_succ,←Nat.mul_assoc,←ih]; omega

def board (p : List (Slot α n)) :=
  Machine.Fixed.supply 0 false (plan g r d v 0 p (prefixTape [false] Field.empty))

def time (p : List (Slot α n)) := 12*age r d p.length+13
def ray (p : List (Slot α n)) := cut g r d p.length+10
def site (p : List (Slot α n)) : Int := ↑(time r d p)-↑(ray g r d p)
def seed (p : List (Slot α n)) : Row := RingScan.row (steps (board g r d v p) 2)

theorem answer (b : g.Works r) (density : g.ticks=12*d) (p : List (Slot α n)) (pos : 0<n) :
    Rule30.run (seed g r d v p) (time r d p) (site g r d p)=decide (walk v p 0=0) := by
  obtain ⟨u,t⟩ := Machine.Fixed.start 0 false (plan g r d v 0 p (prefixTape [false] Field.empty))
  have h : 0<slots n := by unfold slots;omega
  have q := run g r d v b density p 0 (i:=0) (x:=board g r d v p) h (by rw [r.zero];exact u) t
  have m := Flow.terminal (input v) [] ⟨r.p (0+p.length) (walk v p 0),false⟩
    (safe g r d _) q.1 q.2 trivial
  change steps _ (0+15) _=decide (r.p (0+p.length) (walk v p 0)=0) at m
  rw [Nat.zero_add p.length,←steps_add,show 12*age r d p.length+(0+15)=2+time r d p by unfold time;omega,
    steps_add,←run_eq] at m
  have lim (p : List (Slot α n)) (i : Nat) (u : i<slots n) : walk v p i<slots n := by
    induction p generalizing i with
    | nil => exact u
    | cons a p ih => exact ih _ (stays v a i u)
  simp only [r.test _ _ (lim p 0 h)] at m
  simpa only [atTime,Cascade.frame,Int.zero_add,site,ray,seed,board] using m

def window (p : List (Slot α n)) : Row := fun z =>
  if site g r d p-↑(time r d p)≤z ∧ z≤site g r d p+↑(time r d p) then seed g r d v p z else false

theorem program (b : g.Works r) (density : g.ticks=12*d) (w : List (Layer α n)) (pos : 0<n) :
    Rule30.run (window g r d v (order w)) (time r d (order w)) (site g r d (order w))=
      decide ((evaluate v w ⟨0,pos⟩).val=0) := by
  rw [←correct]
  exact Eq.trans (light_cone (fun _ h k=>if_pos ⟨h,k⟩)) (answer g r d v b density _ pos)

end Rule30.Complexity.Sweep.Drift.Isolated
