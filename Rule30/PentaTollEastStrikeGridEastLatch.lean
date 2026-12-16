import Rule30.PentaTollEastStrikeGridMemory

/-! A permanent grant using the original site-168 pickup. Before the
first grant the receiver uses the three-site East entrance. A retained
grant changes the launch packet and forces label 1 on all later slots.
The selected word and the detector coordinates stay fixed. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.EastLatch
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Memory (stored)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def destination (q : Bool) : Two.Feedback.Five.State := if q then 3 else 2
def card : Station.Card := ⟨.report,fun p => destination p.1,false⟩
def digit (q b : Bool) : StrikePort.Digit := if q then 1 else if b then 2 else 0
def command (a : Bool) : Memory.Command := if a then (5,14) else (5,10)
def value (a q b : Bool) := q || (a && b)

def load (a : Bool) (y : Row) :=
  East.circuit false card.slot (Memory.path (command a) (finish y))

theorem launch (q : Bool) : Carries card.slot (stored q) (destination q) := by
  rw [←show card.mode.addr (q,false)=stored q by cases q <;> rfl]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=(q,false)) rfl h

theorem layout (a q b : Bool) :
    (StrikePort.code (digit q b)).testBit 5=q ∧ (StrikePort.code (digit q b)).testBit 4=(!q && b) ∧
    Memory.emit (command a) (digit q b)=value a q b ∧
    Filter.accepts (command a).2 (digit q b)=value a q b := by decide +revert +kernel

variable {x y : Row} {a q : Bool} {n : Nat}

theorem loadPins (a : Bool) (h : Pins x n y) :
    Pins (load a x) (524288+n) (load a y) := by
  have r := East.supplyPins (direct:=false) card.slot (Memory.pathPins (command a) (finishPins h))
  rw [show 69537+(439462+(15289+n))=524288+n by omega] at r
  exact r

/-- A stored high bypasses reception. Before the first grant, the
letter is determined by site 168 on the actual orbit. -/
theorem returned (h : Held x (East.circuit false card.slot y) (stored q)) :
    Held (run x 69537) y (StrikePort.state (digit q (run x 69108 168))) := by
  cases q
  · have c : Carries card.slot (stored false) 2 := launch false
    obtain ⟨_,_,b,r⟩ := East.reading (direct:=false) (y:=y) c h
    have e : ∀v,East.emit false v=StrikePort.state (digit false v) := by decide +kernel
    rw [←b,e] at r
    exact r
  exact East.round (direct:=false) (y:=y) (launch true) h

/-- Phase 1 delays the contact for nine ticks. At the ordinary pickup
tick the protected stock therefore forces the input cell low. -/
theorem bypass {z : Row} (h : HiddenTile.Holly.Home.Contact
    (drift z 69106 (-260)) 1) : run z 69108 168=false := by
  have v := h.1 2 (by decide) 426 (by decide) (by decide)
  rw [Ruler.frame,drift,HiddenTile.Fir.view_run,HiddenTile.Fir.view,←run_add] at v
  exact v.trans (by decide +kernel)

theorem cleared (h : Held x (load a y) (stored true)) : run x 69108 168=false := by
  have r := East.clear (East.installed (direct:=false)
    (y:=Memory.path (command a) (finish y)) (launch true) h)
  have u := r.contact
  rw [East.address] at u
  exact bypass u

theorem cycle (h : Held x (load a y) (stored q)) :
    run x 69537 5=q ∧ run x 69537 4=(!q && run x 69108 168) ∧
    run x 69556 (-8)=value a q (run x 69108 168) ∧
    Window (run x 69537) (value a q (run x 69108 168)) ∧
    Held (run x 524288) y (stored (value a q (run x 69108 168))) := by
  have r := returned (y:=Memory.path (command a) (finish y)) h
  obtain ⟨d,e,p,v⟩ := layout a q (run x 69108 168)
  obtain ⟨l,w,s⟩ := Memory.route (c:=command a) (i:=digit q (run x 69108 168))
    (y:=finish y) r
  rw [p] at l w
  rw [v] at s
  have f := Memory.returns s
  rw [←run_add] at l
  rw [←run_add,←run_add] at f
  exact ⟨(r.data 5 (by decide)).symm.trans d,(r.data 4 (by decide)).symm.trans e,l,w,f⟩

def controller : Controller Bool := ⟨load,fun a {_ _ _} h => loadPins a h⟩
def allowed (k : Nat) := decide (k%14=5)
def supply := controller.supply allowed
def pickup (x : Row) (k : Nat) := run x (524288*k+69108) 168
def granted (x : Row) (j : Nat) : Prop := j%14=5 ∧ run x (524288*j+69108) 168=true
def saved (x : Row) : Nat → Bool
  | 0 => false
  | k+1 => value (allowed k) (saved x k) (pickup x k)

theorem periodic : Controller.Repeats allowed 0 14 := by
  refine ⟨by decide,fun i _ => ?_⟩
  simp only [allowed,Nat.add_mod_right]

theorem history (x : Row) (k : Nat) :
    saved x k=true ↔ ∃j,j<k ∧ granted x j := by
  induction k with
  | zero => simp [saved]
  | succ k ih =>
    simp only [saved,value,Bool.or_eq_true,Bool.and_eq_true,allowed,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,l,g⟩|g)
      · exact ⟨j,by omega,g⟩
      exact ⟨k,by omega,g⟩
    rintro ⟨j,l,g⟩
    by_cases e : j=k
    · subst j;exact .inr g
    exact .inl ⟨j,by omega,g⟩

theorem active (x : Row) (k : Nat) :
    saved x (k+1)=true ↔ ∃j,j≤k ∧ granted x j := by
  rw [history]
  simp only [Nat.lt_succ_iff]

theorem runs (h : Held x (supply 0) (stored false)) (k : Nat) :
    Held (run x (524288*k)) (supply k) (stored (saved x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,saved,pickup,run_add,run_add]
    exact (cycle (a:=allowed k) (q:=saved x k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled allowed k),ih.data⟩).2.2.2.2

theorem readings (h : Held x (supply 0) (stored false)) (k : Nat) :
    run x (524288*k+69537) 5=saved x k ∧
    run x (524288*k+69537) 4=(!(saved x k) && pickup x k) ∧
    run x (524288*k+69556) (-8)=saved x (k+1) ∧
    Window (run x (524288*k+69537)) (saved x (k+1)) := by
  have r := runs h k
  have a := cycle (a:=allowed k) (q:=saved x k) (y:=supply (k+1))
    ⟨r.base.trans (controller.assembled allowed k),r.data⟩
  rw [saved,pickup,run_add,run_add,run_add]
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩

def install := controller.install allowed 0 14 (stored false)

theorem built (u : List Bool) :
    install.row u=controller.row allowed (stored false) u :=
  controller.built periodic (fun k => (runs (controller.seed allowed (stored false) []) k).base) u

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    install.row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (u : List Bool) : Held (install.row u) (supply 0) (stored false) := by
  rw [built]
  exact controller.seed allowed (stored false) u

theorem quiet (u : List Bool) (k : Nat) (h : saved (install.row u) k=true) :
    run (install.row u) (524288*k+69108) 168=false := by
  have r := runs (seed u) k
  rw [h] at r
  rw [run_add]
  exact cleared (a:=allowed k) (y:=supply (k+1))
    ⟨r.base.trans (controller.assembled allowed k),r.data⟩

theorem unique (u : List Bool) {j k : Nat} (a : granted (install.row u) j)
    (b : granted (install.row u) k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|e|l
  · have z := quiet u k ((history _ _).mpr ⟨j,l,a⟩)
    rw [b.2] at z
    exact False.elim ((by decide : true≠false) z)
  · exact e
  have z := quiet u j ((history _ _).mpr ⟨k,l,b⟩)
  rw [a.2] at z
  exact False.elim ((by decide : true≠false) z)

theorem contact (u : List Bool) (k : Nat) :
    run (install.row u) (524288*k+69556) (-8)=true ↔ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [(readings (seed u) k).2.2.1,active]

theorem profile (u : List Bool) :
    Window.Tracks (install.row u) (fun k => saved (install.row u) (k+1)) :=
  fun k => (readings (seed u) k).2.2.2

theorem words (u : List Bool) (t : Nat) :
    pair (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [Window.allTicks (profile u)]
  simp only [active]

theorem permanent (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ∃j,j≤k ∧ granted (install.row u) j :=
  (Window.equivalent (profile u) t).trans (words u t)

end Rule30.Penta.Toll.East.StrikeGrid.EastLatch
