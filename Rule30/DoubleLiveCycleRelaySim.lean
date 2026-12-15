import Rule30.DoubleLiveCycleRelayWait
import Rule30.DoubleLiveCycleFast

/-!
An unaligned seven-label simulation. The positive half starts
with a single 1 placed by mass alone. Restart is detected on the
fixed window and the moving window is acquired by observation.
-/
namespace Rule30.Two.LiveCycle.Relay
open Ruler (frame)
open HeadContact (single fastDistance fastDistance_eq)
open Double.Live (Job encoding seed Fits detector fits_seed seed_right)

def job (i j : Nat) : Job :=
  {Transfer.build i j with word := 2^fastDistance (fastIndex (2*(i+j)))}

def encoder := encoding fun w => job (w.count true) (w.count false)
def install (i j : Nat) := encoder.row (Transfer.input i j)

theorem prepared (i j : Nat) :
    install i j=seed (Transfer.first i j) (Transfer.second i j) (2^depth (i+j)) := by
  rw [install,encoder,Double.Live.encoded]
  simp [Transfer.input,List.count_replicate,job,Transfer.build,fastIndex_eq,fastDistance_eq]
  rfl

theorem incoming (i j : Nat) :
    Fits (install i j) (Transfer.first i j) (Transfer.second i j) := by
  rw [prepared];exact fits_seed _ _ _

theorem single_one (i j : Nat) (k : Int) (a : 0<k) :
    install i j k=decide (k=origin (i+j)) := by
  obtain ⟨u,rfl⟩ : ∃ u : Nat, k=1+↑u := ⟨(k-1).toNat,by omega⟩
  rw [prepared,seed_right,Nat.testBit_two_pow,origin]
  exact decide_eq_decide.mpr (by omega)

theorem initial (i j : Nat) : Hot (i+j) (view (install i j) (origin (i+j))) := by
  refine ⟨0,?_⟩
  intro k l
  have p : 0<origin (i+j)+k := by rw [below] at l;unfold origin;omega
  rw [view,single_one _ _ _ p,Ruler.origin]
  change _=Rule30.Counter.one k
  rw [Rule30.Counter.one]
  exact decide_eq_decide.mpr (by omega)

theorem fires (i j t : Nat) : (detector false).fires (run (install i j) t) ↔
    t=delay i j ∧ (i+j)%2=0 := by
  rw [(incoming i j).event,← (Transfer.initial i j).event,Transfer.alarm_at];rfl

theorem translate (x : Row) (r : Int) (t : Nat) :
    view (run x t) (r+↑t)=frame (view x r) t := by
  funext k
  change run x t (r+↑t+k)=run (PhaseReader.atSite x r) t (k+↑t)
  rw [PhaseReader.shift]
  congr 1
  omega

inductive Rel : Config Label → Row → Prop
  | enter {s : Config Transfer.PC} {x : Row} {r : Int} (a : s.pc≠.grow)
      (h : Front s x) (w : Hot (mass s) (view x r)) (q : mass s%2=1 → Quiet x) :
      Rel (early s) x
  | move {n t : Nat} {o : Bool} {x : Row} {r : Int} (b : n%2=1)
      (h : Arm n o t (view x r)) (q : Quiet x) :
      Rel (state n o t) x

variable {n t : Nat} {o : Bool} {s : Config Transfer.PC} {x : Row} {r : Int}

theorem halt_signal {c : Config Label} (h : Rel c x) :
    (detector false).fires x ↔ stopped program c := by
  cases h with
  | enter a h _ _ => exact h.halt
  | move b h q =>
    have e := h.running
    rw [h.readback] at e
    exact iff_of_false (q 0) e

def spacing (n : Nat) (x : Row) (r : Int) :=
  let d := (Transfer.cue x).2
  let y := run x d
  if Transfer.control y=.grow then d+waitFor n (view y (r+↑d)) else d

theorem handoff (a : s.pc≠.grow) (h : Front s x) (w : Hot (mass s) (view x r))
    (q : mass s%2=1 → Quiet x) (g : ¬stopped program (early s)) :
    let d := spacing (mass s) x r
    0<d ∧ Rel (step program (early s)) (run x d) ∧
      ∀ t<d, ¬(detector false).fires (run x t) := by
  let v := step Transfer.program s
  let d := (Transfer.cue x).2
  obtain ⟨pos,f,quiet,m,_,e⟩ := h.advance a g
  have p : Hot (mass s) (view (run x d) (r+↑d)) := by
    rw [translate];exact w.after _
  dsimp only [spacing]
  rw [project s a,f.label]
  by_cases z : v.pc=.grow
  · rw [if_pos z]
    let k := waitFor (mass s) (view (run x d) (r+↑d))
    have b : mass s%2=1 := (e z).1
    have y : v.y=0 := (e z).2
    have c : early v=state (mass s) true (first (mass s)) := by
      rw [launch_X,←m]
      change early v=⟨.drain,mass v,0⟩
      simp [early,entry,mass,z,y]
    change 0<d+k ∧ Rel (early v) (run x (d+k)) ∧ _
    refine ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),?_,fun u _ => q b u⟩
    rw [c,run_add]
    refine .move (r:=r+↑d+↑k) b ?_ (((q b).after d).after k)
    rw [translate]
    exact p.acquire.2.1
  rw [if_neg z]
  exact ⟨pos,.enter z f (m.symm ▸ p) (fun b => (q (m ▸ b)).after _),quiet⟩

theorem next (b : n%2=1) (h : Arm n o t (view x r)) (q : Quiet x) :
    let d := cost n (view x r)
    0<d ∧ Rel (step program (state n o t)) (run x d) ∧
      ∀ u<d, ¬(detector false).fires (run x u) := by
  dsimp only
  rw [h.source b]
  refine ⟨h.advance.1,.move (r:=r+↑(cost n (view x r))) b ?_ (q.after _),fun u _ => q u⟩
  rw [translate]
  exact h.advance.2

def simulation : Realizes program (detector false) where
  Rel := Rel
  finish := by
    intro c x h g
    exact ⟨0,(halt_signal h).mpr g⟩
  advance := by
    intro c x h g
    cases h with
    | enter a h w q => exact ⟨_,handoff a h w q g⟩
    | move b h q => exact ⟨_,next b h q⟩

theorem valid (i j : Nat) : simulation.Rel ⟨.drain,i,j⟩ (install i j) := by
  let s : Config Transfer.PC := ⟨.drain,i,j⟩
  have h : Front s (install i j) := .carry (t:=0) (incoming i j) (Transfer.initial i j)
    (.drain i j 0 (Nat.zero_le _))
  refine Rel.enter (by intro h;contradiction : s.pc≠.grow) h (initial i j) ?_
  intro b u
  rw [fires]
  change (i+j)%2=1 at b
  omega

theorem correct (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔
    (detector false).eventually (encoder.row (Transfer.input i j)) :=
  simulation.correct (valid i j)

end Rule30.Two.LiveCycle.Relay
