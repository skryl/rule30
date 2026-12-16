import Rule30.PentaTollEastStrikeGridFifoDrain

/-! Any unary gate on the raw FIFO pickup. Only the final eight
operations are changed. The five launch labels and both protected
intervals are unchanged. Thus the visible report depends only on
whether the queue is already empty at the start of the slot. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Admission
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 650

abbrev Command := Bool × Bool
abbrev Program := Nat → Command
def apply (a : Command) (b : Bool) := if b then a.2 else a.1
def off : Command := (false,false)
def allow : Command := (false,true)
def invert : Command := (true,false)
def force : Command := (true,true)

def back (a : Command) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++
    Memory.runOps (if a.1 then
      (if a.2 then [0,0,0,6,5,6,4,1] else [0,0,0,0,6,0,7,5])
      else (if a.2 then [0,0,0,6,1,2,7,5] else [0,6,0,3,7,0,3,7]))

def path (a : Command) (y : Row) :=
  Quint.primary (Strike.pack Drain.front (marker (Strike.pack (back a) y)))
def load (a : Command) (y : Row) := East.circuit false Drain.card.slot (path a (finish y))
def nextPacket (a : Command) (i : Quint.Label) : Quint.Label :=
  [if a.1 then 0 else 3,1,if a.2 then 0 else 3,2,1][i.val]!

theorem allowLoad : load allow=Drain.load := rfl

theorem length (a : Command) : Strike.elapsed (back a)=311336 := by rcases a with ⟨u,v⟩;decide +revert +kernel

theorem phase (a : Command) (i : Quint.Label) :
    Strike.execute (back a) (Memory.start (Drain.secondPhase i))=finalPhase (nextPacket a i) :=
  by rcases a with ⟨u,v⟩;decide +revert +kernel

theorem layout (a : Command) (i : StrikePort.Digit) (b : Bool) :
    nextPacket a (Drain.digit i b)=Bell.packet (advance i (apply a b)) :=
  by rcases a with ⟨u,v⟩;decide +revert +kernel

variable {x y : Row} {j : Quint.Label} {i : StrikePort.Digit} {n : Nat}

theorem loadPins (a : Command) (h : Pins x n y) : Pins (load a x) (524288+n) (load a y) := by
  have r := East.supplyPins (direct:=false) Drain.card.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (back a) (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (a : Command) (h : Held x (path a y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (nextPacket a j)) := by
  let z := Strike.pack (back a) y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) j := h
  have g : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) g
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) g
  rw [Drain.lengths.1,(Drain.phases j).1] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack (back a) y) (Drain.secondPhase j) :=
    Memory.second (y:=z) v.2
  have b := Memory.train (cs:=back a) (y:=y) w
  have t := Sparse.train (cs:=back a) (y:=y) w
  rw [length,(Drain.phases j).2.1,phase,←run_add,←run_add] at b
  rw [length,←run_add] at t
  exact ⟨f.pulse,⟨v.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem cycle (a : Command) (h : Held x (load a y) (Bell.packet i)) :
    run x 69556 (-8)=Drain.empty i ∧ Window (run x 69537) (Drain.empty i) ∧
    Sparse.Zone (run x 69537) (Drain.empty i) ∧
    Held (run x 524288) y (Bell.packet (advance i (apply a (run x 69108 168)))) := by
  have r := Drain.read (i:=i) (y:=path a (finish y)) h
  obtain ⟨p,w,t,s⟩ := route a (y:=finish y) r
  rw [(Drain.layout _ _).2.1] at p w t
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,layout] at f
  exact ⟨p,w,t,f⟩

def controller : Controller Command := ⟨load,fun a {_ _ _} h => loadPins a h⟩
def supply := controller.supply
def install (p : Program) (n r : Nat) := controller.install p n r (Bell.packet 3)
def state (p : Program) (x : Row) : Nat → StrikePort.Digit
  | 0 => 3
  | k+1 => advance (state p x k) (apply (p k) (pickup x k))
def word (p : Program) (x : Row) (k : Nat) := contents (state p x k)

variable {p : Program} {r : Nat}

theorem law (p : Program) (x : Row) (k : Nat) :
    word p x (k+1)=Fifo.step (word p x k) (apply (p k) (pickup x k)) :=
  (action _ _).1

theorem runs (h : Held x (supply p 0) (Bell.packet 3)) (k : Nat) :
    Held (run x (524288*k)) (supply p k) (Bell.packet (state p x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,state,pickup,run_add,run_add]
    exact (cycle (p k) (i:=state p x k) (y:=supply p (k+1))
      ⟨ih.base.trans (controller.assembled p k),ih.data⟩).2.2.2

theorem built (h : Controller.Repeats p n r) (u : List Bool) :
    (install p n r).row u=controller.row p (Bell.packet 3) u :=
  controller.built h (fun k => (runs (controller.seed p (Bell.packet 3) []) k).base) u

theorem east (h : Controller.Repeats p n r) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p n r).row u j=u[(j-8).toNat]?.getD false := by
  rw [built h,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (h : Controller.Repeats p n r) (u : List Bool) :
    Held ((install p n r).row u) (supply p 0) (Bell.packet 3) := by
  rw [built h]
  exact controller.seed p (Bell.packet 3) u

theorem readings (h : Controller.Repeats p n r) (u : List Bool) (k : Nat) :
    let x := (install p n r).row u
    run x (524288*k+69556) (-8)=Drain.empty (state p x k) ∧
    Window (run x (524288*k+69537)) (Drain.empty (state p x k)) ∧
    Sparse.Zone (run x (524288*k+69537)) (Drain.empty (state p x k)) := by
  dsimp only
  let x := (install p n r).row u
  have b := runs (seed h u) k
  have s := cycle (p k) (i:=state p x k) (x:=run x (524288*k)) (y:=supply p (k+1))
    ⟨b.base.trans (controller.assembled p k),b.data⟩
  rw [run_add,run_add]
  exact ⟨s.1,s.2.1,s.2.2.1⟩

theorem pulse (h : Controller.Repeats p n r) (u : List Bool) (t : Nat) :
    let x := (install p n r).row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ word p x k=[] := by
  dsimp only
  let x := (install p n r).row u
  have w : Window.Tracks x (fun k => Drain.empty (state p x k)) :=
    fun k => (readings h u k).2.1
  have z : Sparse.Tracks x (fun k => Drain.empty (state p x k)) :=
    fun k => (readings h u k).2.2
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]
  simp only [(Drain.layout _ false).2.2,word,x]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Admission
