import Rule30.PentaTollEastStrikeGridPaired

/-! A physical heartbeat that stops at the first qualified pair.
The two launches are made on a low permission bit. The late commands
invert that launch bit again to preserve the permission in the packet.
The sensor sees the same two vertical words as in the other receivers. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Heartbeat
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Filter (Mask accepts ordinary)
open Memory (stored binary echoOps middle last)
open EastLatch (allowed)
open Paired (saved granted)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

/-- Labels 0 and 3 represent a missing and a present pulse.
The writing command writes one precisely for label 0. -/
def path (m : Mask) (y : Row) := Filter.primary (ordinary m)
  (Strike.pack echoOps (marker (Strike.pack (Memory.late 1) y)))

theorem durations : Strike.elapsed echoOps=98296 ∧ Strike.elapsed (Memory.late 1)=311336 :=
  ⟨by decide +kernel,(Memory.lengths 0 1).2⟩

variable {x y : Row} {m : Mask} {i : StrikePort.Digit} {a q : Bool} {n : Nat}

theorem pathPins (m : Mask) (h : Pins x n y) :
    Pins (path m x) (439462+n) (path m y) := by
  have r := Filter.primaryPins (ordinary m)
    (packPins echoOps (markerPins (packPins (Memory.late 1) h)))
  rw [durations.1,durations.2,show 14915+(98296+(14915+(311336+n)))=439462+n by omega] at r
  exact r

theorem route (h : Held x (path m y) (StrikePort.state i)) :
    run x 19 (-8)=accepts m i ∧ Window x (accepts m i) ∧
    run x 1464 (-881)=(!accepts m i) ∧ Holly.Held (run x 439462) y (last (!accepts m i)) := by
  let z := Strike.pack (Memory.late 1) y
  have f : Filter.Loaded x (target (Strike.pack echoOps (marker z))) (ordinary m) i := h
  have g : Memory.Launch x (Strike.pack echoOps (marker z)) (Filter.phase (ordinary m) i) :=
    ⟨by decide,f.launch⟩
  rw [(Filter.normal m i).2] at g
  obtain ⟨u,v,w,_⟩ := Memory.echoes (accepts m i)
  have c := g.sound (by decide) (by decide) (by decide) (fun _ => rfl) 486 (by decide)
  have pick : ∀b, (if (7:Nat)=7 ∧ Strike.image 0 b=0 ∧ (486:Nat)=486 then false
      else Strike.carrier 72 7 486)=(!b) := by decide +kernel
  rw [←run_add,pick] at c
  have a := Memory.train (cs:=echoOps) (y:=marker z) g
  rw [durations.1,w,u] at a
  have b := Memory.train (cs:=Memory.late 1) (y:=y) (Memory.second (y:=z) a.2)
  have inv : ∀p, accepts 1 (binary p)=(!p) := by decide +kernel
  rw [durations.2,Memory.update,inv,←run_add,←run_add] at b
  refine ⟨f.pulse.trans (Filter.normal m i).1,
    ⟨a.1,decide (Meter.rotated 7 (middle (binary (accepts m i)))=0),?_,?_⟩,c,b.2⟩
  · exact fun t => decide_eq_true (v t)
  simpa only [decide_eq_true_eq] using b.1

/-- A masked slot pulses on labels 0 and 2. An enabled slot pulses
on label 1 and is silent on label 3. -/
def load (a : Bool) (y : Row) :=
  if a then Paired.circuit (path 7 (finish y))
  else East.circuit false EastLatch.card.slot (path 5 (finish y))

theorem loadPins (a : Bool) (h : Pins x n y) :
    Pins (load a x) (524288+n) (load a y) := by
  rw [show 524288+n=69537+(439462+(15289+n)) by omega]
  cases a
  · exact East.supplyPins (direct:=false) EastLatch.card.slot (pathPins 5 (finishPins h))
  exact Paired.supplyPins (pathPins 7 (finishPins h))

theorem carried {v : Bool} (z : accepts m i=(!v))
    (r : Held (run x 69537) (path m (finish y)) (StrikePort.state i)) :
    run x 69556 (-8)=(!v) ∧ Window (run x 69537) (!v) ∧
    run x 71001 (-881)=v ∧ Held (run x 524288) y (stored v) := by
  obtain ⟨l,w,c,s⟩ := route (m:=m) (i:=i) (y:=finish y) r
  rw [z] at l w
  rw [z,Bool.not_not] at c s
  have f := Memory.returns s
  rw [←run_add] at l c
  rw [←run_add,←run_add] at f
  exact ⟨l,w,c,f⟩

theorem cycle (h : Held x (load a y) (stored q)) :
    let v := Paired.update a q (run x 69108 168) (run x 69116 165)
    run x 69556 (-8)=(!v) ∧ Window (run x 69537) (!v) ∧
    run x 71001 (-881)=v ∧ Held (run x 524288) y (stored v) := by
  cases a
  · have z : ∀u b, accepts 5 (EastLatch.digit u b)=(!u) := by decide +kernel
    exact carried (z q _) (EastLatch.returned (y:=path 5 (finish y)) h)
  let v := Paired.value q (run x 69108 168) (run x 69116 165)
  have r := Paired.returned (y:=path 7 (finish y)) h
  have z : ∀u, accepts 7 (Paired.digit u)=(!u) := by decide +kernel
  rw [(Paired.layout v).1] at r
  exact carried (z v) r

theorem bypass (h : Held x (load a y) (stored true)) : run x 69108 168=false := by
  cases a
  · have r := East.clear (East.installed (direct:=false)
      (y:=path 5 (finish y)) (EastLatch.launch true) h)
    have u := r.contact
    rw [East.address] at u
    exact EastLatch.bypass u
  exact Paired.cleared (y:=path 7 (finish y)) h

def controller : Controller Bool := ⟨load,fun a {_ _ _} h => loadPins a h⟩
def supply := controller.supply allowed
def install := controller.install allowed 0 14 (stored false)

theorem runs (h : Held x (supply 0) (stored false)) (k : Nat) :
    Held (run x (524288*k)) (supply k) (stored (saved x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,Paired.saved,run_add,run_add,run_add]
    exact (cycle (a:=allowed k) (q:=saved x k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled allowed k),ih.data⟩).2.2.2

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
  · have z := quiet u k ((Paired.history _ _).mpr ⟨j,l,a⟩)
    rw [b.2.1] at z
    exact False.elim ((by decide : true≠false) z)
  · exact e
  have z := quiet u j ((Paired.history _ _).mpr ⟨k,l,b⟩)
  rw [a.2.1] at z
  exact False.elim ((by decide : true≠false) z)

/-- In every enabled slot the later raw cell is exactly the
complement of the newly written grant bit, including on a bypass. -/
theorem secondInput (u : List Bool) (k : Nat) (l : k%14=5) :
    run (install.row u) (524288*k+69116) 165=(!(saved (install.row u) (k+1))) := by
  have h : allowed k=true := decide_eq_true l
  have a := slot u k
  rw [h] at a
  rw [saved,h,run_add,run_add]
  exact Paired.late (y:=path 7 (finish (supply (k+1)))) a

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
  rw [Paired.neighbor (y:=path 7 (finish (supply (k+1)))) a b,g]
  rfl

theorem readings (u : List Bool) (k : Nat) :
    let x := install.row u
    run x (524288*k+69556) (-8)=(!(saved x (k+1))) ∧
    Window (run x (524288*k+69537)) (!(saved x (k+1))) ∧
    run x (524288*k+71001) (-881)=saved x (k+1) := by
  have r := cycle (slot u k)
  dsimp only
  rw [Paired.saved,run_add,run_add,run_add,run_add,run_add]
  exact ⟨r.1,r.2.1,r.2.2.1⟩

/-- At +486 inside the expected first window the physical bit is low
when the pulse occurs and high as soon as the pulse is suppressed. -/
theorem markBit (u : List Bool) (k : Nat) :
    run (install.row u) (524288*k+71001) (-881)=true ↔ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [(readings u k).2.2,Paired.active]

theorem on (x : Row) (k : Nat) :
    (!(saved x (k+1)))=true ↔ ¬∃j,j≤k ∧ granted x j := by
  rw [←Paired.active]
  cases saved x (k+1) <;> decide

theorem contact (u : List Bool) (k : Nat) :
    run (install.row u) (524288*k+69556) (-8)=true ↔
      ¬∃j,j≤k ∧ granted (install.row u) j := by
  rw [(readings u k).1,on]

theorem profile (u : List Bool) :
    Window.Tracks (install.row u) (fun k => !(saved (install.row u) (k+1))) :=
  fun k => (readings u k).2.1

theorem words (u : List Bool) (t : Nat) :
    pair (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ¬∃j,j≤k ∧ granted (install.row u) j := by
  rw [Window.allTicks (profile u)]
  simp only [on]

/-- A sensor at site −881 reads the same two fixed words at every tick,
without a phase input. Its successive starts are exactly 524288 apart
until the first eligible 10. There are no other starts. -/
theorem pulse (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ¬∃j,j≤k ∧ granted (install.row u) j :=
  (Window.equivalent (profile u) t).trans (words u t)

theorem uninterrupted (u : List Bool) (h : ¬∃j,granted (install.row u) j) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 := by
  rw [pulse]
  exact ⟨fun ⟨k,d,_⟩ => ⟨k,d⟩,fun ⟨k,d⟩ => ⟨k,d,fun ⟨j,_,e⟩ => h ⟨j,e⟩⟩⟩

theorem interrupted (u : List Bool) {j : Nat} (h : granted (install.row u) j) (t : Nat) :
    single (install.row u) t ↔ ∃k,k<j ∧ t=524288*k+70515 := by
  rw [pulse]
  constructor
  · rintro ⟨k,d,p⟩
    exact ⟨k,Nat.lt_of_not_ge (fun l => p ⟨j,l,h⟩),d⟩
  rintro ⟨k,l,d⟩
  refine ⟨k,d,?_⟩
  rintro ⟨i,r,g⟩
  have := unique u h g
  omega

theorem stops (u : List Bool) :
    (∃n,∀t,n≤t → ¬single (install.row u) t) ↔ ∃j,granted (install.row u) j := by
  constructor
  · rintro ⟨n,p⟩
    apply Classical.byContradiction
    intro h
    exact p (524288*n+70515) (by omega) ((uninterrupted u h _).mpr ⟨n,rfl⟩)
  rintro ⟨j,g⟩
  refine ⟨524288*j+70515,fun t d p => ?_⟩
  obtain ⟨k,l,e⟩ := (interrupted u g t).mp p
  omega

/-- A finite test at one fixed site. The preceding pulse is the
reference, so no external phase or clock is needed. -/
def missed (x : Row) (t : Nat) := single x t ∧ ¬single x (t+524288)

theorem missed_iff (u : List Bool) (t : Nat) :
    missed (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ granted (install.row u) (k+1) := by
  constructor
  · rintro ⟨p,n⟩
    obtain ⟨k,d,q⟩ := (pulse u t).mp p
    refine ⟨k,d,?_⟩
    apply Classical.byContradiction
    intro e
    refine n ((pulse u _).mpr ⟨k+1,by omega,?_⟩)
    rintro ⟨j,l,g⟩
    by_cases f : j=k+1
    · exact e (f ▸ g)
    exact q ⟨j,by omega,g⟩
  rintro ⟨k,d,g⟩
  rw [missed,interrupted u g,interrupted u g]
  refine ⟨⟨k,by omega,d⟩,?_⟩
  rintro ⟨i,l,a⟩
  omega

theorem detected (u : List Bool) :
    (∃t,missed (install.row u) t) ↔ ∃j,granted (install.row u) j := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨k,_,g⟩ := (missed_iff u t).mp p
    exact ⟨k+1,g⟩
  rintro ⟨j,g⟩
  cases j with
  | zero => exact False.elim ((by decide : (0:Nat)%14≠5) g.1)
  | succ k => exact ⟨_,(missed_iff u _).mpr ⟨k,rfl,g⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Heartbeat
