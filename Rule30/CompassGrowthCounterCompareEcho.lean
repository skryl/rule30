import Rule30.CompassGrowthCounterCompareTime

/-!
The fixed origin sees an actual copy of the visited DECJZ gate
during the handoff. Its entire pre-write and post-write upper
suffixes agree with the earlier gate, including after a single
intervention at that earlier gate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Guard (stamp address)
open Fast.Timer (detector fires)

theorem repeated (j r n : Nat) {i : Int} (e : -↑(Guard.depth j)≤i) :
    Fast.origin (r+period j*n) i=Fast.origin r i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_comm _ (period j)]
    have l := Guard.order (show j<j+1 by omega)
    exact ((Guard.toggle _ (j+1)).2 i (by omega)).trans ih

variable {k : Nat} (p : Program k) (c : State k) (i : Nat)

def visited := state (initial p c) i
def output := visit (input p c) i
def extent := Guard.depth (address p c i)

theorem live : Live p (current p c i) (visited p c i) := ((installed p c).trajectory i).1

theorem pre :
    (visited p c i).data=Fast.origin (absolute p c i-1) := by
  have y := ((installed p c).trajectory i).2.1
  rw [visited,y,(Guard.regular p c).synced.2,absolute,stamp,
    show Guard.start p c+(elapsed (initial p c) i+1)-1=Guard.start p c+elapsed (initial p c) i by omega,
    Fast.origin,Fast.origin,Ruler.add]
  rfl

theorem post :
    (output p c i).data=Fast.origin (absolute p c i) := by
  have y := (loop p c i).1
  rw [started,prepare,(Guard.regular p c).synced.2] at y
  rw [output,y,Fast.origin,Fast.origin,absolute,Ruler.add Rule30.Counter.one]
  rfl

theorem relation : output p c i=Table.post (visited p c i) := by
  rw [output,visit,started]
  rfl

variable {p c i} {loss : Nat}

namespace Valid

theorem position (v : Valid p c i loss) :
    port (output p c i)= -(extent p c i:Int) := Guard.port_at p c i v.test

theorem before (v : Valid p c i loss) {j : Int} (h : -1≤j) :
    run (seed p c i loss) (time p c i loss-1) j=
      (visited p c i).data (j+1-↑(extent p c i)) := by
  obtain ⟨n,e⟩ := v.wait
  have b := v.between
  have l : 0<absolute p c i := by unfold absolute stamp;omega
  have r : Guard.start p c+(time p c i loss-1)=absolute p c i-1+period (address p c i)*n := by
    omega
  rw [seed,Guard.moving,r,pre,
    show j+↑(shift p c i loss)-↑(time p c i loss-1:Nat)=j+1-↑(extent p c i) by unfold extent;omega]
  exact repeated _ _ _ (by unfold extent;omega)

theorem after (v : Valid p c i loss) {j : Int} (h : 0≤j) :
    run (seed p c i loss) (time p c i loss) j=(output p c i).data (j-↑(extent p c i)) := by
  obtain ⟨n,e⟩ := v.wait
  have b := v.between
  rw [seed,Guard.moving,e,post,
    show j+↑(shift p c i loss)-↑(time p c i loss)=j-↑(extent p c i) by unfold extent;omega]
  exact repeated _ _ _ (by unfold extent;omega)

theorem decision (v : Valid p c i loss) :
    let t := time p c i loss
    let x := run (seed p c i loss) t
    let z := output p c i
    let q := current p c i
    stamp p c i<t ∧ t<stamp p c (i+1) ∧
      x 0=bit z ∧ bit z=decide (active p c i=0) ∧
      (detector.fires x ↔ active p c i=0) ∧
      relay z=⟨k,p,update p q (x 0)⟩ ∧ update p q (x 0)=Two.step p q := by
  have g := v.between
  have z : run (seed p c i loss) (time p c i loss) 0=bit (output p c i) := by
    rw [v.after (by omega : (0:Int)≤0),bit,v.position,Int.zero_sub]
  have y : bit (output p c i)=expected p (current p c i) := (loop p c i).2.2.1
  have f : bit (output p c i)=decide (active p c i=0) := by
    rw [y,expected,if_pos v.test];rfl
  have a : update p (current p c i) (run (seed p c i loss) (time p c i loss) 0)=
      Two.step p (current p c i) := by rw [z,y,actual]
  refine ⟨by omega,g.2.2,z,f,?_,?_,a⟩
  · rw [fires,z,f,decide_eq_true_iff]
  rw [a,relation]
  exact (live p c i).observe.2.2.1

theorem causal (v : Valid p c i loss) :
    let t := time p c i loss
    let x := seed p c i loss
    let y := altered p c i loss
    (∀ r<t, ∀ j≥0, y r j=run x r j) ∧
      y t 0=(!bit (output p c i)) ∧
      (∀ j>0, y t j=run x t j) ∧
      (detector.fires (y t) ↔ active p c i≠0) := by
  have h := v.between
  have r := Guard.response p c (shift p c i loss) i v.test (by omega)
  rw [h.2.1] at r
  have f := v.decision
  have g : altered p c i loss (time p c i loss) 0=(!bit (output p c i)) := by
    have q : altered p c i loss (time p c i loss) 0≠bit (output p c i) :=
      fun e => r.2.1 (e.trans f.2.2.1.symm)
    exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ q
  refine ⟨r.1,g,r.2.2,?_⟩
  rw [fires,g,f.2.2.2.1]
  simp

end Valid

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
