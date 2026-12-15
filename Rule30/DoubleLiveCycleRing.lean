import Rule30.CompassGrowthCounterStopGate
import Rule30.CompassGrowthCounterSeed
import Rule30.DoubleLiveTransferFree

/-!
An endless transfer ring on the recurring Compass suffix. Use the
even auxiliary input. Then neither direction ever exits to stop.
The width is fixed by the input mass. No lower rays are required.
-/
namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame add same)

def start (n j : Nat) := Stop.Visit.move j true ((layout n).start 0)

theorem valid_start (n j : Nat) : Stop.Valid (layout n) 0 (start n j) :=
  ⟨Nat.le_refl _,((layout n).bounds 0).2.1,fun h => by contradiction⟩

theorem start_report (n j : Nat) :
    Stop.report (layout n) 0 (start n j)=⟨.test true false,n,0⟩ := by
  simp [Stop.report,start,Stop.state,Stop.odd,(layout n).size,Nat.add_sub_cancel_left]
  rfl

def view (x : Row) (r : Int) : Row := fun i => x (r+i)

structure Ring (n : Nat) (p : Stop.Visit) (x : Row) (r : Int) : Prop where
  valid : Stop.Valid (layout n) 0 p
  matchAt : ∀ i≥(layout n).aux 0, view x r i=Stop.row (layout n) 0 p i

variable {n : Nat} {p : Stop.Visit} {x : Row} {r : Int}

theorem Ring.active (h : Ring n p x r) : Stop.Active p := by
  cases p with
  | move _ _ _ => trivial
  | stop => have g : Stop.odd 0=true := h.valid;contradiction

theorem Ring.running (h : Ring n p x r) :
    ¬stopped Stop.program (Stop.report (layout n) 0 p) :=
  fun g => ((Stop.stopped _ _ p).mp g) h.active

/-- The current moving window exposes its own source registers,
the delay to the next instruction and the direction write. -/
theorem Ring.live (h : Ring n p x r) :
    let q := layout n
    let y := view x r
    Stop.read q y=Stop.report q 0 p ∧ Stop.delayFrom q y=Stop.cost q 0 p ∧
      Stop.exit q y=false ∧ frame y 1 (q.ray 0)=(y (q.ray 0) ^^ y (q.ray 0+2)) := by
  cases p with
  | stop => exact False.elim h.active
  | move j o s =>
    obtain ⟨a,b,f,w⟩ := Stop.observe _ _ h.valid h.matchAt
    refine ⟨a,b,?_,w⟩
    apply Bool.eq_false_iff.mpr
    intro g
    have z := Stop.fresh _ _ h.valid
    rw [f.mp g] at z
    have e : Stop.odd 0=true := z
    contradiction

theorem Ring.next (h : Ring n p x r) :
    let q := layout n
    let t := Stop.cost q 0 p
    0<t ∧ Ring n (Stop.next q 0 p) (run x t) (r+↑t) := by
  obtain ⟨a,_,e⟩ := Stop.advance _ _ h.valid h.active
  refine ⟨a,Stop.fresh _ _ h.valid,?_⟩
  intro i l
  rw [← e]
  have g := same h.matchAt (Stop.cost (layout n) 0 p) i l
  have ext (t : Nat) (j : Int) : run (view x r) t j=run x t (r+j) := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,Int.add_sub_assoc,Int.add_assoc]
  rw [frame,ext,show r+(i+↑(Stop.cost (layout n) 0 p))=r+↑(Stop.cost (layout n) 0 p)+i
    by omega] at g
  exact g

theorem Ring.tick (h : Ring n p x r) :
    let q := layout n
    let t := Stop.delayFrom q (view x r)
    0<t ∧ Ring n (Stop.next q 0 p) (run x t) (r+↑t) ∧
      Stop.read q (view (run x t) (r+↑t))=step Stop.program (Stop.read q (view x r)) := by
  dsimp only
  rw [h.live.2.1,h.live.1]
  exact ⟨h.next.1,h.next.2,h.next.2.live.1.trans (Stop.instruction _ _ h.valid)⟩

/-- At each test, the existing two-ray gate is the actual zero flag. -/
theorem Ring.zero (h : Ring n p x r) {o a : Bool}
    (e : (Stop.read (layout n) (view x r)).pc=.test o a) :
    let s := Stop.read (layout n) (view x r)
    let k := (layout n).ray 0
    view x r k=o ∧ view x r (k+2)=decide ((if o then s.x else s.y)=0) := by
  let q := layout n
  have u : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
  rw [h.live.1] at e ⊢
  cases p with
  | stop => exact False.elim h.active
  | move j dir s =>
    have c := (Stop.gate q 0 h.valid).transfer (z:=view x r)
      (fun i l => h.matchAt i (Int.le_trans (Int.le_of_lt u) l))
    have k : q.start 0≤s ∧ s≤q.finish 0 := ⟨h.valid.1,h.valid.2.1⟩
    have size := q.size 0
    change (Stop.report q 0 _).pc=_ at e
    change view x r (q.ray 0)=_ ∧ view x r (q.ray 0+2)=
      decide ((if o then (Stop.report q 0 _).x else (Stop.report q 0 _).y)=0)
    rw [c.2.1,c.2.2.1]
    cases dir <;> cases g : Stop.odd (s-q.start 0) <;>
      simp [Stop.report,Stop.state,g] at e
    all_goals
      have m : (s-q.start 0)%2≠1 := of_decide_eq_false g
      obtain ⟨rfl,_⟩ := e
      simp [Stop.report,Stop.state]
      omega

end Rule30.Two.LiveCycle
