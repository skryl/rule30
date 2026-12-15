import Rule30.DoubleTapeProbeFinite

/-! Repeated physical arithmetic driven by geometric zero.
The prepared lower word is identical at all visits and independent
of the initial distance. Each visit has a fresh pair of registers,
with the first actual borrow supplying the second command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler Routing.Op
set_option Elab.async false

def cost (r : Registers) := 404+r.period
def script (r : Registers) := make (r.make (fun _ => false))
def disk (r : Registers) (p : Bool) (n : Nat) := place (cost r) p n (script r)
def start (x : Row) (t : Nat) := shift (run x (t+404)) t

variable {x y : Row} {p : Bool} {n i w : Nat} {r : Registers}

theorem window (x : Row) (t u : Nat) :
    run (frame x t) u=shift (run x (t+u)) t := by
  funext j
  have h := congrFun (Ruler.add x t u) (j-↑u)
  change run x (t+u) (j-↑u+↑(t+u:Nat))=run (frame x t) u (j-↑u+↑u) at h
  rw [Int.sub_add_cancel,show j-↑u+↑(t+u:Nat)=j+↑t by omega] at h
  exact h.symm

theorem time.space (w i : Nat) : time w i+w<time w (i+1) := by
  rw [time.steps,time.steps w (i+1),Nat.mul_succ]
  refine Nat.add_lt_add_left ?_ _
  have a : w<2^w := Nat.lt_two_pow_self
  rw [time,duration,count,Nat.mul_one]
  omega

theorem Ready.finite (h : Ready x (404+w) p n (make y)) (le : i≤n) :
    let z := start x (time (404+w) i)
    ∃ u, Above z u w ∧ Down u y ∧ Mode u (state (p ^^ decide (i=n))) := by
  let b := frame x (time (404+w) i)
  let a : Row := fun j => if j< -2 then make y (j+2) else b j
  have e := h.advance le
  have l : Down a (make y) := by
    intro j hi
    rw [shift]
    dsimp only [a]
    rw [if_pos (by omega),show j+ -2+2=j by omega]
  have left : Above b a (404+w) := by
    intro j hi
    dsimp only [a]
    split
    · have f := e.2 (j+2) (by omega) (by omega)
      rwa [shift,show j+2+ -2=j by omega] at f
    rfl
  have m : Mode a (state false) :=
    e.1.probe.1.copy (fun j lo => (left j (by omega)).symm)
  have s : Probe.sample a=(p ^^ decide (i=n)) := by
    have z := left.evolve (k:=0) (t:=11) (by omega) 11 (by omega)
    exact z.symm.trans (h.sample le)
  have t := Probe.send l m
  rw [s] at t
  have u := left.evolve (k:=w) (t:=404) (Nat.le_refl _)
  unfold b at u
  rw [window] at u
  exact ⟨_,u,t⟩

theorem Ready.arithmetic (h : Ready x (cost r) p n (make (r.make y))) (le : i≤n) :
    let t := time (cost r) i
    let q := p ^^ decide (i=n)
    run x (t+11) ↑(t+11:Nat)=q ∧ r.Trace (start x t) q ∧
    Mode (shift (run x (t+cost r)) t) (closed (r.gate q)) := by
  obtain ⟨u,a,l,m⟩ := h.finite le
  have v := a.pair (r:=r) l m
  refine ⟨(h.gate le (by unfold cost;omega)).1,v,?_⟩
  have o := v.output
  rw [v.result,start,←window,←run_add,window] at o
  exact o

theorem disk.live (r : Registers) (p : Bool) (n : Nat) :
    Ready (disk r p n) (cost r) p n (script r) := place.ready ..

theorem disk.every (r : Registers) (p : Bool) (le : i≤n) :
    let t := time (cost r) i
    let x := disk r p n
    let q := p ^^ decide (i=n)
    run x (t+11) ↑(t+11:Nat)=q ∧ r.Trace (start x t) q ∧
    Mode (shift (run x (t+cost r)) t) (closed (r.gate q)) :=
  Ready.arithmetic (r:=r) (y:=fun _ => false) (disk.live ..) le

theorem disk.read (r : Registers) (p : Bool) (le : i≤n) :
    let t := time (cost r) i
    let x := disk r p n
    let q := p ^^ decide (i=n)
    r.after (start x t)+q.toNat=r.before+r.a.size*r.b.size*(r.gate q).toNat ∧
    (run x (t+cost r) (↑t-2)=false ↔ q=true ∧ r.a.value=0 ∧ r.b.value=0) := by
  obtain ⟨_,v,m⟩ := disk.every r p le
  have b := v.balance
  rw [v.result] at b
  refine ⟨b,?_⟩
  have o := m.now 0 (by unfold width;omega)
  rw [shift,show (-2:Int)+↑(0:Nat)+↑(time (cost r) i)=↑(time (cost r) i)-2 by omega] at o
  rw [o,←Registers.gate.true_iff]
  cases r.gate (p ^^ decide (i=n)) <;> decide

theorem disk.onlyZero (r : Registers) (le : i≤n) :
    let t := time (cost r) i
    let x := disk r false n
    run x (t+cost r) (↑t-2)=false ↔ i=n ∧ r.a.value=0 ∧ r.b.value=0 := by
  simpa only [Bool.false_xor,decide_eq_true_eq] using (disk.read r false le).2

theorem disk.positive (r : Registers) (le : i≤n) :
    let t := time (cost r) i
    let x := disk r true n
    run x (t+cost r) (↑t-2)=false ↔ i<n ∧ r.a.value=0 ∧ r.b.value=0 := by
  simpa [show i≠n ↔ i<n by omega] using (disk.read r true le).2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
