import Rule30.PentaTollEastStrikeGridMemoryRoute
import Rule30.PentaTollEyeCausal
import Rule30.PentaTollEyeLatchRegisters

/-! Every 524288 ticks, read a fresh eastern cell into a physical
two-bit packet alongside a retained bit. A periodic western instruction
writes an arbitrary Boolean function to the next slot. It can emit a
selected ordered pair, mute the output or emit the written value. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Memory
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Filter (accepts)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def card : Eye.Card := ⟨.report,fun p => Eye.launchState p.1,true⟩
def load (c : Command) (y : Row) := card.load (path c (finish y))
def label (q b : Bool) : StrikePort.Digit := if b then (if q then 3 else 2) else (if q then 1 else 0)
def test (c : Command) (q b : Bool) := emit c (label q b)
def write (c : Command) (q b : Bool) := accepts c.2 (label q b)

variable {x y z : Row} {c : Command} {n : Nat} {q : Bool}

theorem loadPins (c : Command) (h : Pins x n y) :
    Pins (load c x) (524288+n) (load c y) := by
  have a := card.same (pathPins c (finishPins h))
  rw [show 69537+(439462+(15289+n))=524288+n by omega] at a
  exact a

/-- The reception proof even tolerates replacing the entire eastern
half-line from site 220 onward at pickup time. The admission, write
and physical return continue to use the new bit. -/
theorem receive (h : Held x (load c y) (stored q))
    (e : ∀i : Int,i<220 → z i=run x 69193 i) :
    run z 344 5=q ∧ run z 344 4=z 220 ∧
    run z 363 (-8)=test c q (z 220) ∧
    Window (run z 344) (test c q (z 220)) ∧
    Held (run z 455095) y (stored (write c q (z 220))) := by
  have a : Eye.addr card.mode (q,false)=stored q := by cases q <;> rfl
  rw [←a] at h
  have r := Eye.Card.alternate (p:=(q,false)) (c:=card) (q:=q)
    (y:=path c (finish y)) h rfl rfl e
  have d := EyeLatch.read (q:=q) (b:=z 220) r
  rw [show Eye.state q (z 220)=StrikePort.state (label q (z 220)) by cases q <;> cases z 220 <;> rfl] at r
  obtain ⟨p,w,b⟩ := route (c:=c) (i:=label q (z 220)) (y:=finish y) r
  have f := returns b
  rw [←run_add] at p
  rw [←run_add,←run_add] at f
  exact ⟨d.2.1,d.1,p,w,f⟩

theorem cycle (h : Held x (load c y) (stored q)) :
    run x 69537 5=q ∧ run x 69537 4=run x 69193 220 ∧
    run x 69556 (-8)=test c q (run x 69193 220) ∧
    Window (run x 69537) (test c q (run x 69193 220)) ∧
    Held (run x 524288) y (stored (write c q (run x 69193 220))) := by
  have a := receive (z:=run x 69193) h (fun _ _ => rfl)
  simp only [←run_add] at a
  exact a

def controller : Controller Command := ⟨load,fun c {_ _ _} h => loadPins c h⟩
abbrev Program := Nat → Command
abbrev supply := controller.supply
def pickup (x : Row) (k : Nat) := run x (524288*k+69193) 220

def register (p : Program) (x : Row) (q : Bool) : Nat → Bool
  | 0 => q
  | k+1 => write (p k) (register p x q k) (pickup x k)

def event (p : Program) (x : Row) (q : Bool) (k : Nat) :=
  test (p k) (register p x q k) (pickup x k)

variable {p : Program} {r : Nat}

theorem runs (h : Held x (supply p 0) (stored q)) (k : Nat) :
    Held (run x (524288*k)) (supply p k) (stored (register p x q k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,register,pickup,run_add,run_add]
    exact (cycle (c:=p k) (q:=register p x q k) (y:=supply p (k+1))
      ⟨ih.base.trans (controller.assembled p k),ih.data⟩).2.2.2.2

theorem readings (h : Held x (supply p 0) (stored q)) (k : Nat) :
    run x (524288*k+69537) 5=register p x q k ∧
    run x (524288*k+69537) 4=pickup x k ∧
    run x (524288*k+69556) (-8)=event p x q k ∧
    Window (run x (524288*k+69537)) (event p x q k) := by
  have r := runs h k
  have a := cycle (c:=p k) (q:=register p x q k) (y:=supply p (k+1))
    ⟨r.base.trans (controller.assembled p k),r.data⟩
  rw [event,pickup,run_add,run_add,run_add]
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩

abbrev install (p : Program) (q : Bool) (n r : Nat) := controller.install p n r (stored q)

theorem built (h : Controller.Repeats p n r) (q : Bool) (u : List Bool) :
    (install p q n r).row u=controller.row p (stored q) u :=
  controller.built h (fun k => (runs (controller.seed p (stored q) []) k).base) u

theorem east (h : Controller.Repeats p n r) (q : Bool) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p q n r).row u j=u[(j-8).toNat]?.getD false := by
  rw [built h,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem unedited (h : Controller.Repeats p n r) (q : Bool) (u : List Bool) :
    let x := (install p q n r).row u
    (∀k, Held (run x (524288*k)) (supply p k) (stored (register p x q k)) ∧
      run x (524288*k+69537) 5=register p x q k ∧
      run x (524288*k+69537) 4=pickup x k ∧
      run x (524288*k+69556) (-8)=event p x q k) ∧
    (∀t, single x t ↔ pair x t) ∧
    ∀t, pair x t ↔ ∃k,t=524288*k+70515 ∧ event p x q k=true := by
  rw [built h]
  have a := controller.seed p (stored q) u
  have b := readings (q:=q) (p:=p) a
  have w : Window.Tracks (controller.row p (stored q) u)
      (event p (controller.row p (stored q) u) q) := fun k => (b k).2.2.2
  exact ⟨fun k => ⟨runs a k,(b k).1,(b k).2.1,(b k).2.2.1⟩,
    Window.equivalent w,Window.allTicks w⟩

end Rule30.Penta.Toll.East.StrikeGrid.Memory
