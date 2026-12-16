import Rule30.PentaTollEastStrikeGridFifoClosed
import Rule30.PentaTollEastStrikeGridFifoSweep

/-! Two inputs differing only at site 7 with a common uniform control.
A singleton zero drains in one operation and a singleton one cycles
forever. The stationary sparse signal occurs exactly on empty slots,
with no assumptions on the eastern data or on the pickup history. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Reference
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 650

def back : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps [0,6,0,3,7,3,4,1]
def path (y : Row) :=
  Quint.primary (Strike.pack Drain.front (marker (Strike.pack back y)))

def nextPacket (i : Quint.Label) : Quint.Label := [1,0,1,4,0][i.val]!
theorem lengths : Strike.elapsed Drain.front=98296 ∧ Strike.elapsed back=311336 :=
  by decide +kernel

theorem phases (i : Quint.Label) :
    (Quint.phase i=0 ↔ Quint.high i=true) ∧ (Drain.secondPhase i=0 ↔ Quint.high i=true) ∧
      Strike.execute back (Memory.start (Drain.secondPhase i))=finalPhase (nextPacket i) :=
  by decide +revert +kernel

def card : Station.Card :=
  ⟨.high,fun p => if p.1 then (if p.2 then 2 else 0) else (if p.2 then 1 else 3),false⟩
def load (y : Row) := East.circuit false card.slot (path (finish y))

theorem layout (i : StrikePort.Digit) (b : Bool) :
    East.output false (card.dest (Closed.args i)) b=Drain.digit i b ∧
    nextPacket (Drain.digit i b)=Closed.packet (advance i false) :=
  by decide +revert +kernel

theorem launch (i : StrikePort.Digit) :
    Carries card.slot (Closed.packet i) (card.dest (Closed.args i)) := by
  have d : ∀j,card.mode.addr (Closed.args j)=Closed.packet j := by decide +kernel
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=Closed.args i) rfl h

variable {x y : Row} {j : Quint.Label} {i : StrikePort.Digit} {n : Nat}

theorem loadPins (h : Pins x n y) : Pins (load x) (524288+n) (load y) := by
  have r := East.supplyPins (direct:=false) card.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins back (finishPins h)))))
  rw [lengths.1,lengths.2,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (h : Held x (path y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (nextPacket j)) := by
  let z := Strike.pack back y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) j := h
  have g : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have a := Memory.train (cs:=Drain.front) (y:=marker z) g
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) g
  rw [lengths.1,(phases j).1] at a s
  have w : Memory.Launch (run x 113211) (Strike.pack back y) (Drain.secondPhase j) :=
    Memory.second (y:=z) a.2
  have b := Memory.train (cs:=back) (y:=y) w
  have t := Sparse.train (cs:=back) (y:=y) w
  rw [lengths.2,(phases j).2.1,(phases j).2.2,←run_add,←run_add] at b
  rw [lengths.2,←run_add] at t
  exact ⟨f.pulse,⟨a.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem cycle (h : Held x (load y) (Closed.packet i)) :
    run x 69556 (-8)=Drain.empty i ∧ Window (run x 69537) (Drain.empty i) ∧
    Sparse.Zone (run x 69537) (Drain.empty i) ∧
    Held (run x 524288) y (Closed.packet (advance i false)) := by
  have r := East.round (direct:=false) (y:=path (finish y)) (launch i) h
  rw [(layout i (East.pin x)).1] at r
  obtain ⟨p,w,t,s⟩ := route (y:=finish y) r
  rw [(Drain.layout _ _).2.1] at p w t
  have f := returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,(layout _ _).2] at f
  exact ⟨p,w,t,f⟩

def controller : Controller Unit := ⟨fun _ => load,fun _ {_ _ _} h => loadPins h⟩
def supply := controller.supply program
def install (b : Bool) := controller.install program 0 1 (Closed.packet (Closed.initial b))

theorem runs {b : Bool} (h : Held x (supply 0) (Closed.packet (Closed.initial b))) (k : Nat) :
    Held (run x (524288*k)) (supply k) (Closed.packet (Closed.held b k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,Closed.held,run_add]
    exact (cycle (i:=Closed.held b k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled program k),ih.data⟩).2.2.2

theorem built (b : Bool) (u : List Bool) :
    (install b).row u=controller.row program (Closed.packet (Closed.initial b)) u :=
  controller.built (p:=program) (n:=0) (r:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun k => (runs (b:=b) (controller.seed program (Closed.packet (Closed.initial b)) []) k).base) u

theorem east (b : Bool) (u : List Bool) (j : Int) (l : 8≤j) :
    (install b).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (b : Bool) (u : List Bool) :
    Held ((install b).row u) (supply 0) (Closed.packet (Closed.initial b)) := by
  rw [built]
  exact controller.seed program (Closed.packet (Closed.initial b)) u

theorem difference (u : List Bool) (j : Int) :
    (install false).row u j≠(install true).row u j ↔ j=7 := by
  rw [built,built,Controller.row,Controller.row]
  by_cases l : j<0
  · simp [l,show j≠7 by omega]
  by_cases g : j<8
  · rw [if_neg l,if_neg l,if_pos g,if_pos g]
    have a : ∀i : Fin 8,
        ((Two.Feedback.Five.packet (Closed.packet (Closed.initial false))).testBit i.val≠
         (Two.Feedback.Five.packet (Closed.packet (Closed.initial true))).testBit i.val ↔ i.val=7) :=
      by decide +kernel
    exact (a ⟨j.toNat,by omega⟩).trans (by change j.toNat=7 ↔ j=7;omega)
  simp [l,g,show j≠7 by omega]

theorem registers (b : Bool) (u : List Bool) (k : Nat) :
    let y := run ((install b).row u) (524288*k)
    y 7=(contents (Closed.held b k)).headD false ∧
    (y 5=false ↔ contents (Closed.held b k)=[]) ∧
    (y 5 && !y 4)=beat (Closed.held b k) := by
  dsimp only
  have r := runs (b:=b) (seed b u) k
  have sample (j : Nat) (l : j<8) :
      run ((install b).row u) (524288*k) j=
      (Two.Feedback.Five.packet (Closed.packet (Closed.held b k))).testBit j := by
    simpa only [Int.zero_add] using (r.data j l).symm
  rw [show (7:Int)=↑(7:Nat) by rfl,sample _ (by decide),
    show (5:Int)=↑(5:Nat) by rfl,sample _ (by decide),
    show (4:Int)=↑(4:Nat) by rfl,sample _ (by decide)]
  exact Closed.observe _

theorem readings (b : Bool) (u : List Bool) (k : Nat) :
    let x := (install b).row u
    run x (524288*k+69556) (-8)=Drain.empty (Closed.held b k) ∧
    Window (run x (524288*k+69537)) (Drain.empty (Closed.held b k)) ∧
    Sparse.Zone (run x (524288*k+69537)) (Drain.empty (Closed.held b k)) := by
  dsimp only
  have r := runs (b:=b) (seed b u) k
  have s := cycle (x:=run ((install b).row u) (524288*k)) (i:=Closed.held b k) (y:=supply (k+1))
    ⟨r.base.trans (controller.assembled program k),r.data⟩
  rw [run_add,run_add]
  exact ⟨s.1,s.2.1,s.2.2.1⟩

theorem state (b : Bool) (k : Nat) : Drain.empty (Closed.held b k)=true ↔ b=false ∧ 0<k := by
  cases b
  · cases k with
    | zero => simp [Closed.held,Closed.initial,Drain.empty]
    | succ k => simp [Closed.stopped,Drain.empty]
  by_cases p : k%2=0
  · rw [show k=2*(k/2) by omega,(Closed.alive _).1]
    simp [Drain.empty]
  rw [show k=2*(k/2)+1 by omega,(Closed.alive _).2]
  simp [Drain.empty]

theorem physical (b : Bool) (u : List Bool) (t : Nat) :
    let x := (install b).row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ run x (524288*k) 5=false := by
  dsimp only
  have w : Window.Tracks ((install b).row u) (fun k => Drain.empty (Closed.held b k)) :=
    fun k => (readings b u k).2.1
  have z : Sparse.Tracks ((install b).row u) (fun k => Drain.empty (Closed.held b k)) :=
    fun k => (readings b u k).2.2
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]
  simp only [(registers b u _).2.1,(Drain.layout _ false).2.2]

theorem pulse (b : Bool) (u : List Bool) (t : Nat) :
    Sparse.probe ((install b).row u) t ↔ b=false ∧ ∃n,t=524288*n+594803 := by
  refine (physical b u t).trans ?_
  simp only [(registers b u _).2.1,←(Drain.layout _ false).2.2,state]
  constructor
  · rintro ⟨k,d,l,g⟩
    exact ⟨l,k-1,by omega⟩
  rintro ⟨l,n,d⟩
  exact ⟨n+1,by omega,l,by omega⟩

theorem silence (u : List Bool) (t : Nat) : ¬Sparse.probe ((install true).row u) t := by
  simp [pulse]

theorem listener (u : List Bool) (t : Nat) (l : 524288≤t) :
    ∃v,t≤v ∧ v<t+524288 ∧ v+116828<t+641116 ∧ Sparse.probe ((install false).row u) v := by
  let j := (t-70516)/524288
  exact ⟨524288*j+594803,by unfold j;omega,by unfold j;omega,by unfold j;omega,
    (pulse false u _).mpr ⟨rfl,j,rfl⟩⟩

theorem returnsWest (b : Bool) (u : List Bool) : Sweep.Returns ((install b).row u) :=
  Sweep.west controller (fun k => (runs (b:=b) (seed b u) k).base)

theorem guard (b : Bool) (u : List Bool) (k : Nat) :
    run ((install b).row u) (524288*k+69556) (-17)=false := by
  let x := (install b).row u
  let y := supply (k+1)
  have r := runs (b:=b) (seed b u) k
  have s : Held (run x (524288*k)) (load y) (Closed.packet (Closed.held b k)) :=
    ⟨r.base.trans (controller.assembled program k),r.data⟩
  have a := East.round (direct:=false) (y:=path (finish y)) (launch (Closed.held b k)) s
  rw [run_add,show 69556=69537+19 by decide,run_add]
  exact Sweep.quiet
    (y:=target (Strike.pack Drain.front (marker (Strike.pack back (finish y))))) a

theorem moving (b : Bool) (u : List Bool) (t : Nat) :
    Sweep.hit ((install b).row u) t ↔ b=false ∧ ∃n,t=1048576*n+593844 := by
  rw [Sweep.locate (returnsWest b u) (guard b u)]
  have atOdd (n : Nat) (e : t=1048576*n+593844) :
      run ((install b).row u) t (-8)=true ↔ b=false := by
    rw [show t=524288*(2*n+1)+69556 by omega,(readings b u _).1,state]
    simp
  constructor
  · rintro ⟨n,d,h⟩
    exact ⟨(atOdd n d).mp h,n,d⟩
  rintro ⟨h,n,d⟩
  exact ⟨n,d,(atOdd n d).mpr h⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Reference
