import Rule30.PentaTollEastStrikeGridPairedInstall

/-! A two-pickup qualification at the original Grid coordinates and a
retained grant. Only the enabled slot changes its entrance. The first
qualified pair causes an alarm on this and every subsequent slot. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Paired
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Memory (stored)
open EastLatch (allowed)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def enabled (y : Row) := circuit (Memory.path (5,8) (finish y))
def load (a : Bool) (y : Row) := if a then enabled y else EastLatch.load false y
def update (a q g b : Bool) := if a then value q g b else q
def digit (v : Bool) : StrikePort.Digit := if v then 3 else 1

theorem layout (v : Bool) :
    Duet.destination (symbol v)=StrikePort.state (digit v) ∧
    (StrikePort.code (digit v)).testBit 4=v ∧
    Memory.emit (5,8) (digit v)=v ∧ Filter.accepts 8 (digit v)=v :=
  by decide +revert +kernel

variable {x y : Row} {a q : Bool} {n : Nat}

theorem loadPins (a : Bool) (h : Pins x n y) :
    Pins (load a x) (524288+n) (load a y) := by
  cases a
  · exact EastLatch.loadPins false h
  have r := supplyPins (Memory.pathPins (5,8) (finishPins h))
  rw [show 69537+(439462+(15289+n))=524288+n by omega] at r
  exact r

theorem signal (h : Held x (enabled y) (stored q)) :
    let v := value q (run x 69108 168) (run x 69116 165)
    run x 69537 4=v ∧ run x 69556 (-8)=v ∧
    Window (run x 69537) v ∧ Held (run x 524288) y (stored v) := by
  let v := value q (run x 69108 168) (run x 69116 165)
  have r := returned (y:=Memory.path (5,8) (finish y)) h
  obtain ⟨d,e,p,z⟩ := layout v
  change Held _ _ (Duet.destination (symbol v)) at r
  rw [d] at r
  obtain ⟨l,w,s⟩ := Memory.route (c:=(5,8)) (i:=digit v) (y:=finish y) r
  rw [p] at l w
  change HiddenTile.Holly.Held _ _ (Memory.last (Filter.accepts 8 (digit v))) at s
  rw [z] at s
  have f := Memory.returns s
  rw [←run_add] at l
  rw [←run_add,←run_add] at f
  exact ⟨(r.data 4 (by decide)).symm.trans e,l,w,f⟩

theorem cycle (h : Held x (load a y) (stored q)) :
    let v := update a q (run x 69108 168) (run x 69116 165)
    run x 69556 (-8)=v ∧ Window (run x 69537) v ∧
    Held (run x 524288) y (stored v) := by
  cases a
  · have z := (EastLatch.cycle (a:=false) (y:=y) h).2.2
    rw [show EastLatch.value false q (run x 69108 168)=q by cases q <;> rfl] at z
    exact z
  exact (signal (y:=y) h).2

theorem bypass (h : Held x (load a y) (stored true)) : run x 69108 168=false := by
  cases a
  · exact EastLatch.cleared (a:=false) (y:=y) h
  exact cleared (y:=Memory.path (5,8) (finish y)) h

def controller : Controller Bool := ⟨load,fun a {_ _ _} h => loadPins a h⟩
def supply := controller.supply allowed
def granted (x : Row) (j : Nat) : Prop :=
  j%14=5 ∧ run x (524288*j+69108) 168=true ∧ run x (524288*j+69116) 165=false
def saved (x : Row) : Nat → Bool
  | 0 => false
  | k+1 => update (allowed k) (saved x k)
      (run x (524288*k+69108) 168) (run x (524288*k+69116) 165)

theorem advance (x : Row) (k : Nat) :
    saved x (k+1)=true ↔ saved x k=true ∨ granted x k := by
  by_cases h : k%14=5 <;> simp [saved,update,allowed,value,granted,h]

theorem history (x : Row) (k : Nat) :
    saved x k=true ↔ ∃j,j<k ∧ granted x j := by
  induction k with
  | zero => simp [saved]
  | succ k ih =>
    rw [advance,ih]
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
    rw [Nat.mul_succ,saved,run_add,run_add,run_add]
    exact (cycle (a:=allowed k) (q:=saved x k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled allowed k),ih.data⟩).2.2

def install := controller.install allowed 0 14 (stored false)

theorem built (u : List Bool) :
    install.row u=controller.row allowed (stored false) u :=
  controller.built EastLatch.periodic
    (fun k => (runs (controller.seed allowed (stored false) []) k).base) u

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    install.row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (u : List Bool) : Held (install.row u) (supply 0) (stored false) := by
  rw [built]
  exact controller.seed allowed (stored false) u

theorem slot (u : List Bool) (k : Nat) :
    Held (run (install.row u) (524288*k)) (load (allowed k) (supply (k+1)))
      (stored (saved (install.row u) k)) := by
  have r := runs (seed u) k
  exact ⟨r.base.trans (controller.assembled allowed k),r.data⟩

theorem quiet (u : List Bool) (k : Nat) (h : saved (install.row u) k=true) :
    run (install.row u) (524288*k+69108) 168=false := by
  have r := slot u k
  rw [h] at r
  rw [run_add]
  exact bypass r

theorem unique (u : List Bool) {j k : Nat} (a : granted (install.row u) j)
    (b : granted (install.row u) k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|e|l
  · have z := quiet u k ((history _ _).mpr ⟨j,l,a⟩)
    rw [b.2.1] at z
    exact False.elim ((by decide : true≠false) z)
  · exact e
  have z := quiet u j ((history _ _).mpr ⟨k,l,b⟩)
  rw [a.2.1] at z
  exact False.elim ((by decide : true≠false) z)

theorem readings (u : List Bool) (k : Nat) :
    let x := install.row u
    run x (524288*k+69556) (-8)=saved x (k+1) ∧
    Window (run x (524288*k+69537)) (saved x (k+1)) := by
  have r := cycle (slot u k)
  dsimp only
  rw [saved,run_add,run_add,run_add,run_add]
  exact ⟨r.1,r.2.1⟩

theorem contact (u : List Bool) (k : Nat) :
    run (install.row u) (524288*k+69556) (-8)=true ↔ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [(readings u k).1,active]

theorem profile (u : List Bool) :
    Window.Tracks (install.row u) (fun k => saved (install.row u) (k+1)) :=
  fun k => (readings u k).2

theorem words (u : List Bool) (t : Nat) :
    pair (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [Window.allTicks (profile u)]
  simp only [active]

theorem permanent (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ∃j,j≤k ∧ granted (install.row u) j :=
  (Window.equivalent (profile u) t).trans (words u t)

/-- In every enabled slot the later raw cell is exactly the
complement of the newly written grant bit, including on a bypass. -/
theorem secondInput (u : List Bool) (k : Nat) (l : k%14=5) :
    run (install.row u) (524288*k+69116) 165=(!(saved (install.row u) (k+1))) := by
  have h : allowed k=true := decide_eq_true l
  have a := slot u k
  rw [h] at a
  rw [saved,h,run_add,run_add]
  exact late (y:=Memory.path (5,8) (finish (supply (k+1)))) a

theorem adjacent (u : List Bool) (k : Nat) (l : k%14=5)
    (g : run (install.row u) (524288*k+69108) 168=true)
    (b : run (install.row u) (524288*k+69108) 169=false) :
    granted (install.row u) k := by
  have q : saved (install.row u) k=false := by
    cases h : saved (install.row u) k
    · rfl
    have p := quiet u k h
    rw [g] at p
    exact False.elim ((by decide : true≠false) p)
  have a := slot u k
  rw [q,show allowed k=true from decide_eq_true l] at a
  refine ⟨l,g,?_⟩
  rw [run_add] at g b ⊢
  rw [neighbor (y:=Memory.path (5,8) (finish (supply (k+1)))) a b,g]
  rfl

theorem prefixPins (n k : Nat) (p : ∀i,i<k → allowed (n+i)=false) :
    Pins (supply n) (524288*k+68942) (EastLatch.supply n) := by
  induction k generalizing n with
  | zero =>
    intro j l u
    rw [supply,EastLatch.supply,controller.assembled allowed n j u,
      EastLatch.controller.assembled allowed n j u]
    change load (allowed n) (supply (n+1)) j=
      EastLatch.load (allowed n) (EastLatch.supply (n+1)) j
    cases allowed n
    · have h : Pins (supply (n+1)) 0 (EastLatch.supply (n+1)) := by intro i d s;omega
      exact EastLatch.loadPins false h j (by omega) u
    exact front (Memory.path (5,8) (finish (supply (n+1))))
      (Memory.path (EastLatch.command true) (finish (EastLatch.supply (n+1)))) j (by omega) u
  | succ k ih =>
    have e : allowed n=false := by simpa using p 0 (by omega)
    have z := ih (n+1) (by
      intro i l
      rw [show n+1+i=n+(i+1) by omega]
      exact p _ (by omega))
    intro j l u
    rw [supply,EastLatch.supply,controller.assembled allowed n j u,
      EastLatch.controller.assembled allowed n j u]
    change load (allowed n) (supply (n+1)) j=
      EastLatch.load (allowed n) (EastLatch.supply (n+1)) j
    rw [e]
    exact EastLatch.loadPins false z j (by omega) u

/-- At the first authorized slot the two entrances see the same
first pickup on every finite eastern input. Later slots can differ. -/
theorem first (u : List Bool) :
    run (install.row u) (524288*5+69108) 168=
      run (EastLatch.install.row u) (524288*5+69108) 168 := by
  have p : ∀i,i<5 → allowed (0+i)=false := by
    intro i h
    simp [allowed,show i%14≠5 by omega]
  rw [built,EastLatch.built]
  apply light_cone
  intro j l _
  rw [Controller.row,Controller.row]
  by_cases e : j<0
  · rw [if_pos e,if_pos e]
    exact prefixPins 0 5 p j (by omega) e
  rw [if_neg e,if_neg e]

end Rule30.Penta.Toll.East.StrikeGrid.Paired
