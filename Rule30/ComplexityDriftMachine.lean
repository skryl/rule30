import Rule30.ComplexityDriftProgram

/-!
The same physical detector serves every position of a numeric schedule.
Only its specified count values have to work. Every continuation is
available after the counted trigger and the correction block.
-/
namespace Rule30.Complexity.Sweep.Drift
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n δ : Nat} {f : Nat → Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {j i : Nat}

structure Sensor where
  ticks : Nat
  width : Nat
  pack : Tape → Tape

namespace Sensor
variable (g : Sensor) (r : Schedule α n) (v : α → Bool)

def Gives (a k : Nat) :=
  ∀ {x s : Tape} {j : Nat}, 2≤j → Running x j a false → drop x j=g.pack s →
    Running (steps x g.ticks) (j+g.width) k (decide (a=0)) ∧
    drop (steps x g.ticks) (j+g.width)=s

def Works := ∀t i, i<slots n → g.Gives (r.p t i) (r.out t i)

theorem bounded (b : Bounded n δ f) (α : Type)
    (u : ∀i, i≤limit n δ → g.Gives i (f i)) :
    g.Works (schedule α b) := fun t i h =>
  u _ ((sequence b t).bound i (by unfold slots at h;omega))

theorem sparse (c : Chain n) (α : Type)
    (u : ∀i, i<slots n → g.Gives (c.p i) (c.out i)) :
    g.Works (c.scan α) := fun _ i h => u i h

def delay := g.ticks+3636*r.length
def span := g.width+5308*r.length

def plan : Nat → List (Slot α n) → Tape → Tape
  | _,[],s => s
  | t,a::p,s => g.pack (Flow.load (input v) (r.issue t a) (plan (t+1) p s))

theorem run (b : g.Works r) (p : List (Slot α n)) (t : Nat)
    (hj : 2≤j) (hi : i<slots n) (h : Running x j (r.p t i) false)
    (d : drop x j=g.plan r v t p s) :
    Running (steps x (g.delay r*p.length)) (j+g.span r*p.length)
      (r.p (t+p.length) (walk v p i)) false ∧
    drop (steps x (g.delay r*p.length)) (j+g.span r*p.length)=s := by
  induction p generalizing x i j t with
  | nil => simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,walk];exact ⟨h,d⟩
  | cons a p ih =>
    rw [plan] at d
    obtain ⟨u,w⟩ := b t i hi hj h d
    obtain ⟨l,e⟩ := r.moves t a v i hi
    have y := Flow.execute (input v) (r.issue t a) ⟨r.out t i,decide (r.p t i=0)⟩
      (by omega) u w l
    rw [r.size,e,←steps_add,Nat.add_assoc] at y
    have z := ih (t+1) (by omega) (stays v a i hi) y.1 y.2
    rw [←steps_add,Nat.add_assoc j (g.width+5308*r.length),show t+1+p.length=t+(p.length+1) by omega] at z
    rw [walk,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ (g.delay r),
      Nat.add_comm _ (g.span r)]
    exact z

def board (p : List (Slot α n)) :=
  Machine.Fixed.supply 0 false (g.plan r v 0 p (prefixTape [false] Field.empty))

def time (p : List (Slot α n)) := g.delay r*p.length+13
def ray (p : List (Slot α n)) := 16+g.span r*p.length+10
def site (p : List (Slot α n)) : Int := ↑(g.time r p)-↑(g.ray r p)
def seed (p : List (Slot α n)) : Row := RingScan.row (steps (g.board r v p) 2)

theorem answer (b : g.Works r) (p : List (Slot α n)) (pos : 0<n) :
    Rule30.run (g.seed r v p) (g.time r p) (g.site r p)=decide (walk v p 0=0) := by
  obtain ⟨u,t⟩ := Machine.Fixed.start 0 false (g.plan r v 0 p (prefixTape [false] Field.empty))
  have h : 0<slots n := by unfold slots;omega
  have q := g.run r v b p 0 (i:=0) (by decide) h (by rw [r.zero];exact u) t
  have m := Flow.terminal (input v) [] ⟨r.p (0+p.length) (walk v p 0),false⟩
    (by omega) q.1 q.2 trivial
  change steps _ (0+15) _=decide (r.p (0+p.length) (walk v p 0)=0) at m
  rw [←steps_add,show g.delay r*p.length+(0+15)=2+g.time r p by unfold time;omega,
    steps_add,←run_eq] at m
  have lim (p : List (Slot α n)) (i : Nat) (u : i<slots n) : walk v p i<slots n := by
    induction p generalizing i with
    | nil => exact u
    | cons a p ih => exact ih _ (stays v a i u)
  simp only [r.test _ _ (lim p 0 h)] at m
  simpa only [atTime,Cascade.frame,Int.zero_add,site,ray,seed,board] using m

def window (p : List (Slot α n)) : Row := fun z =>
  if g.site r p-↑(g.time r p)≤z ∧ z≤g.site r p+↑(g.time r p) then g.seed r v p z else false

theorem program (b : g.Works r) (w : List (Layer α n)) (pos : 0<n) :
    Rule30.run (g.window r v (order w)) (g.time r (order w)) (g.site r (order w))=
      decide ((evaluate v w ⟨0,pos⟩).val=0) := by
  rw [←correct]
  exact Eq.trans (light_cone (fun _ h k=>if_pos ⟨h,k⟩)) (g.answer r v b _ pos)

theorem cost (w : List (Layer α n)) :
    g.time r (order w)=(g.ticks+3636*r.length)*(w.length*n)+13 ∧
    g.ray r (order w)=16+(g.width+5308*r.length)*(w.length*n)+10 := by
  simp only [time,ray,size,delay,span,and_self]

end Sensor

end Rule30.Complexity.Sweep.Drift
