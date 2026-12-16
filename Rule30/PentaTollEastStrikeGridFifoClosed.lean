import Rule30.PentaTollEastStrikeGridFifo

/-! A reference installation that does not need any condition on the
eastern input. One bit at startup selects a singleton zero or one.
The zero drains and the one runs with a periodic physical heartbeat
forever. The western control and every other cell are identical. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Closed
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def packet (i : StrikePort.Digit) : Two.Feedback.Five.State := [3,4,0,1][i.val]!
def args (i : StrikePort.Digit) := (i.val.testBit 0,!(i.val.testBit 1))
def card : Station.Card :=
  ⟨.high,fun p => if p.1 then (if p.2 then 2 else 3) else 0,false⟩
def load (y : Row) := East.circuit false card.slot (Fifo.path true (finish y))

theorem observe (i : StrikePort.Digit) :
    let a := Two.Feedback.Five.packet (packet i)
    a.testBit 7=(contents i).headD false ∧
    (a.testBit 5=false ↔ contents i=[]) ∧
    (a.testBit 5 && !a.testBit 4)=beat i :=
  by decide +revert +kernel

theorem launch (i : StrikePort.Digit) :
    Carries card.slot (packet i) (card.dest (args i)) := by
  have d : ∀j,card.mode.addr (args j)=packet j := by decide +kernel
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=args i) rfl h

theorem layout (i : StrikePort.Digit) (b : Bool) :
    East.output false (card.dest (args i)) b=StrikePort.state (label i b) ∧
    destination true (label i b)=packet (advance i false) :=
  by decide +revert +kernel

variable {x y : Row} {i : StrikePort.Digit} {n : Nat}

theorem loadPins (h : Pins x n y) : Pins (load x) (524288+n) (load y) := by
  rw [show 524288+n=69537+(439462+(15289+n)) by omega]
  exact East.supplyPins (direct:=false) card.slot (pathPins true (finishPins h))

theorem cycle (h : Held x (load y) (packet i)) :
    run x 69556 (-8)=beat i ∧ Window (run x 69537) (beat i) ∧
    Held (run x 524288) y (packet (advance i false)) := by
  have r := East.round (direct:=false) (y:=Fifo.path true (finish y)) (launch i) h
  rw [(layout i (East.pin x)).1] at r
  obtain ⟨p,w,_,s⟩ := route true (y:=finish y) r
  rw [(action _ _).2] at p w
  have f := returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,(layout _ _).2] at f
  exact ⟨p,w,f⟩

def initial (b : Bool) : StrikePort.Digit := if b then 1 else 0
def held (b : Bool) : Nat → StrikePort.Digit
  | 0 => initial b
  | k+1 => advance (held b k) false

theorem law (b : Bool) (k : Nat) :
    contents (held b (k+1))=step (contents (held b k)) false := (action _ _).1

theorem stopped (k : Nat) : held false (k+1)=2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [held,ih];rfl

theorem alive (n : Nat) : held true (2*n)=1 ∧ held true (2*n+1)=3 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : held true (2*(n+1))=1 := by
      rw [show 2*(n+1)=2*n+1+1 by omega,held,ih.2]
      rfl
    exact ⟨e,by rw [held,e];rfl⟩

theorem emits (b : Bool) (k : Nat) : beat (held b k)=true ↔ b=true ∧ ∃n,k=2*n+1 := by
  cases b
  · cases k with
    | zero => simp [held,initial,beat]
    | succ k => simp [stopped,beat]
  constructor
  · intro h
    by_cases d : k%2=0
    · rw [show k=2*(k/2) by omega,(alive _).1] at h
      exact False.elim ((by decide : beat 1≠true) h)
    exact ⟨rfl,k/2,by omega⟩
  rintro ⟨_,n,rfl⟩
  rw [(alive _).2]
  rfl

def controller : Controller Unit := ⟨fun _ => load,fun _ {_ _ _} h => loadPins h⟩
def supply := controller.supply program
def install (b : Bool) := controller.install program 0 1 (packet (initial b))

theorem runs {b : Bool} (h : Held x (supply 0) (packet (initial b))) (k : Nat) :
    Held (run x (524288*k)) (supply k) (packet (held b k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,held,run_add]
    exact (cycle (i:=held b k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled program k),ih.data⟩).2.2

theorem built (b : Bool) (u : List Bool) :
    (install b).row u=controller.row program (packet (initial b)) u :=
  controller.built (p:=program) (n:=0) (r:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun k => (runs (b:=b) (controller.seed program (packet (initial b)) []) k).base) u

theorem east (b : Bool) (u : List Bool) (j : Int) (l : 8≤j) :
    (install b).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (b : Bool) (u : List Bool) :
    Held ((install b).row u) (supply 0) (packet (initial b)) := by
  rw [built]
  exact controller.seed program (packet (initial b)) u

theorem difference (u : List Bool) (j : Int) :
    (install false).row u j≠(install true).row u j ↔ j=7 := by
  rw [built,built,Controller.row,Controller.row]
  by_cases l : j<0
  · simp [l,show j≠7 by omega]
  by_cases g : j<8
  · rw [if_neg l,if_neg l,if_pos g,if_pos g]
    have a : ∀i : Fin 8,
        ((Two.Feedback.Five.packet (packet (initial false))).testBit i.val≠
         (Two.Feedback.Five.packet (packet (initial true))).testBit i.val ↔ i.val=7) :=
      by decide +kernel
    exact (a ⟨j.toNat,by omega⟩).trans (by change j.toNat=7 ↔ j=7;omega)
  simp [l,g,show j≠7 by omega]

theorem registers (b : Bool) (u : List Bool) (k : Nat) :
    let y := run ((install b).row u) (524288*k)
    y 7=(contents (held b k)).headD false ∧
    (y 5=false ↔ contents (held b k)=[]) ∧
    (y 5 && !y 4)=beat (held b k) := by
  dsimp only
  have r := runs (b:=b) (seed b u) k
  have sample (j : Nat) (l : j<8) :
      run ((install b).row u) (524288*k) j=
      (Two.Feedback.Five.packet (packet (held b k))).testBit j := by
    simpa only [Int.zero_add] using (r.data j l).symm
  rw [show (7:Int)=↑(7:Nat) by rfl,sample _ (by decide),
    show (5:Int)=↑(5:Nat) by rfl,sample _ (by decide),
    show (4:Int)=↑(4:Nat) by rfl,sample _ (by decide)]
  exact observe _

theorem profile (b : Bool) (u : List Bool) :
    Window.Tracks ((install b).row u) (fun k => beat (held b k)) := by
  intro k
  have r := runs (b:=b) (seed b u) k
  rw [run_add]
  exact (cycle (x:=run ((install b).row u) (524288*k)) (i:=held b k) (y:=supply (k+1))
    ⟨r.base.trans (controller.assembled program k),r.data⟩).2.1

theorem pulse (b : Bool) (u : List Bool) (t : Nat) :
    single ((install b).row u) t ↔ b=true ∧ ∃n,t=1048576*n+594803 := by
  rw [Window.equivalent (profile b u),Window.allTicks (profile b u)]
  constructor
  · rintro ⟨k,d,p⟩
    obtain ⟨v,n,l⟩ := (emits b _).mp p
    exact ⟨v,n,by omega⟩
  rintro ⟨v,n,d⟩
  exact ⟨2*n+1,by omega,(emits b _).mpr ⟨v,n,rfl⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Closed
