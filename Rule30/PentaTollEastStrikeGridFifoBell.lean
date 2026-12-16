import Rule30.PentaTollEastStrikeGridFifo

/-! A positive report from the FIFO. Both launches and the return
are unchanged. The station card interchanges the two packet bits.
Label 1 now reports a zero or an empty queue. After a first report
the same local words recur every 524288 ticks. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Bell
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def packet (i : StrikePort.Digit) : Two.Feedback.Five.State := [0,2,1,3][i.val]!
def args (i : StrikePort.Digit) := (i.val.testBit 1,i.val.testBit 0)
def card : Station.Card :=
  ⟨.report,fun p => if p.2 then (if p.1 then 0 else 2) else 3,false⟩
def load (y : Row) := East.circuit false card.slot (Fifo.path false (finish y))
def signal (i : StrikePort.Digit) := decide (i=0 ∨ i=2)
def digit (i : StrikePort.Digit) (b : Bool) : StrikePort.Digit :=
  if i=1 then (if b then 2 else 0) else if i=3 then 3 else 1

theorem observe (i : StrikePort.Digit) :
    let a := Two.Feedback.Five.packet (packet i)
    a.testBit 4=(contents i).headD false ∧
    (a.testBit 4=false ∧ a.testBit 5=true ↔ contents i=[]) ∧
    (signal i=true ↔ contents i=[false] ∨ contents i=[]) :=
  by decide +revert +kernel

theorem layout (i : StrikePort.Digit) (b : Bool) :
    StrikePort.state (targetPacket (digit i b))=packet (advance i b) ∧
    Memory.matchesPacket 1 (digit i b)=signal i :=
  by decide +revert +kernel

theorem launch (i : StrikePort.Digit) :
    Carries card.slot (packet i) (card.dest (args i)) := by
  have d : ∀j,card.mode.addr (args j)=packet j := by decide +kernel
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=args i) rfl h

variable {x y : Row} {i : StrikePort.Digit} {n : Nat}

theorem loadPins (h : Pins x n y) : Pins (load x) (524288+n) (load y) := by
  rw [show 524288+n=69537+(439462+(15289+n)) by omega]
  exact East.supplyPins (direct:=false) card.slot (pathPins false (finishPins h))

theorem read (h : Held x (East.circuit false card.slot y) (packet i)) :
    Held (run x 69537) y (StrikePort.state (digit i (run x 69108 168))) := by
  by_cases l : i=1
  · subst i
    have c : Carries card.slot (packet 1) 2 := launch 1
    obtain ⟨_,_,b,r⟩ := East.reading (direct:=false) (y:=y) c h
    have e : ∀v,East.emit false v=StrikePort.state (digit 1 v) := by decide +kernel
    rw [←b,e] at r
    exact r
  have r := East.round (direct:=false) (y:=y) (launch i) h
  have e : ∀j, j≠1 → ∀u v,East.output false (card.dest (args j)) u=StrikePort.state (digit j v) :=
    by decide +kernel
  rw [e i l _ (run x 69108 168)] at r
  exact r

theorem cycle (h : Held x (load y) (packet i)) :
    run x 69556 (-8)=signal i ∧ Window (run x 69537) (signal i) ∧
    Held (run x 524288) y (packet (advance i (run x 69108 168))) := by
  have r := read (y:=Fifo.path false (finish y)) h
  obtain ⟨p,w,_,s⟩ := route false (y:=finish y) r
  rw [(layout _ _).2] at p w
  have f := returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,destination,if_neg (by decide), (layout _ _).1] at f
  exact ⟨p,w,f⟩

def controller : Controller Unit := ⟨fun _ => load,fun _ {_ _ _} h => loadPins h⟩
def supply := controller.supply program
def install := controller.install program 0 1 (packet 3)

theorem runs (h : Held x (supply 0) (packet 3)) (k : Nat) :
    Held (run x (524288*k)) (supply k) (packet (held x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,held,pickup,run_add,run_add]
    exact (cycle (i:=held x k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled program k),ih.data⟩).2.2

theorem built (u : List Bool) : install.row u=controller.row program (packet 3) u :=
  controller.built (p:=program) (n:=0) (r:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun k => (runs (controller.seed program (packet 3) []) k).base) u

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    install.row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (u : List Bool) : Held (install.row u) (supply 0) (packet 3) := by
  rw [built]
  exact controller.seed program (packet 3) u

theorem registers (u : List Bool) (k : Nat) :
    let x := install.row u
    let y := run x (524288*k)
    y 4=(queue x k).headD false ∧
    (y 4=false ∧ y 5=true ↔ queue x k=[]) := by
  dsimp only
  have r := runs (seed u) k
  have h : run (install.row u) (524288*k) 4=
      (Two.Feedback.Five.packet (packet (held (install.row u) k))).testBit 4 :=
    (r.data 4 (by decide)).symm
  have b : run (install.row u) (524288*k) 5=
      (Two.Feedback.Five.packet (packet (held (install.row u) k))).testBit 5 :=
    (r.data 5 (by decide)).symm
  rw [h,b]
  exact ⟨(observe _).1,(observe _).2.1⟩

theorem profile (u : List Bool) :
    Window.Tracks (install.row u) (fun k => signal (held (install.row u) k)) := by
  intro k
  have r := runs (seed u) k
  rw [run_add]
  exact (cycle (x:=run (install.row u) (524288*k)) (i:=held (install.row u) k) (y:=supply (k+1))
    ⟨r.base.trans (controller.assembled program k),r.data⟩).2.1

theorem announced (x : Row) (k : Nat) :
    signal (held x k)=true ↔ ∃n,2*n+2≤k ∧ release x n := by
  have notify : ∀i b,signal (advance i b)=true ↔
      signal i=true ∨ (i=1 ∧ b=true) := by decide +kernel
  have singleton : ∀i,contents i=[true] ↔ i=1 := by decide +kernel
  induction k with
  | zero =>
    have h : signal (held x 0)=false := rfl
    rw [h]
    exact iff_of_false (by decide) (fun ⟨_,l,_⟩ => by omega)
  | succ k ih =>
    rw [held,notify]
    constructor
    · rintro (p|⟨s,b⟩)
      · obtain ⟨n,l,g⟩ := ih.mp p
        exact ⟨n,by omega,g⟩
      have h : k=2*(k/2)+1 := by
        by_cases e : k=2*(k/2)
        · exact False.elim ((even x _).1 (by rw [←e];exact s))
        omega
      refine ⟨k/2,by omega,?_⟩
      rw [release,queue,singleton,←h]
      exact ⟨s,b⟩
    rintro ⟨n,l,g⟩
    by_cases e : k=2*n+1
    · right
      rw [e]
      exact ⟨(singleton _).mp g.1,g.2⟩
    exact .inl (ih.mpr ⟨n,by omega,g⟩)

/-- One occurrence already certifies that the queue drains.
The same word recurs unconditionally once every slot thereafter. -/
theorem pulse (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 ∧
      ∃n,2*n+2≤k ∧ release (install.row u) n := by
  rw [Window.equivalent (profile u),Window.allTicks (profile u)]
  simp only [announced]

theorem detectsEmpty (u : List Bool) :
    (∃t,single (install.row u) t) ↔ ∃k,queue (install.row u) k=[] := by
  rw [termination]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨_,_,n,_,g⟩ := (pulse _ _).mp m
    exact ⟨n,g⟩
  rintro ⟨n,g⟩
  exact ⟨_,(pulse _ _).mpr ⟨2*n+2,rfl,n,Nat.le_refl _,g⟩⟩

/-- A listener starting at any sufficiently late time gets a new
report in less than a full slot, without knowing the phase. -/
theorem late (u : List Bool) :
    (∃k,queue (install.row u) k=[]) ↔
    ∃s,∀t,s≤t → ∃v,t≤v ∧ v<t+524288 ∧ single (install.row u) v := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := (termination _).mp h
    refine ⟨524288*(2*n+2),fun t d => ?_⟩
    let k := (t+453772)/524288
    exact ⟨524288*k+70515,by unfold k;omega,by unfold k;omega,
      (pulse u _).mpr ⟨k,rfl,n,by unfold k;omega,g⟩⟩
  rintro ⟨s,p⟩
  obtain ⟨v,_,_,m⟩ := p s (Nat.le_refl _)
  exact (detectsEmpty u).mp ⟨v,m⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Bell
