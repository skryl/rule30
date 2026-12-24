import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepMarker

/-! A high bit recovered from an arbitrary field, a local marker and
the subsequent controller on the *same physical row*. The source
may itself be the result of an earlier comparison program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Carrier (ray)

def splice (p : Port) (d : Nat) (x : Row) (cs : List Cell) (s : Bool) :=
  (path p d).attach cs s x

def report (x : Row) (t : Nat) (q : Bool) :=
  marker x t ∧ (∀u : Nat,u<t → ¬marker x u) ∧
  Rule30.run x (t+17) (↑(t+17:Nat)+1)=q ∧ Rule30.run x (t+17) (↑(t+17:Nat)+2)=true

theorem signal {p : Port} {x : Row} (h : record (p.atRow x))
    (d : Nat) (cs : List Cell) (s : Bool) :
    report (splice p d x cs s) (tick p d+88) (High.answer (p.atRow x)) := by
  have r := received h d
  have f (t : Nat) :
      pair (east (splice p d x cs s) t)=line x (distance p d) t :=
    follows _ _ _ _ _ _
  have a := first (x:=splice p d x cs s) (n:=tick p d) (k:=distance p d)
    (fun i l => (f i).trans (r.1 i l))
  have v := (f (tick p d+105)).trans r.2
  rw [pair,site,site,Prod.mk.injEq] at v
  rw [report,show tick p d+88+17=tick p d+105 by omega]
  exact ⟨a.1,a.2,v⟩

theorem resume {p : Port} {x : Row} (h : record (p.atRow x))
    (d : Nat) (cs : List Cell) (s : Bool) :
    let y := splice p d x cs s
    let v := (path p d).next cs
    let q := eval (High.answer (p.atRow x)) cs
    Latch.ready (v.atRow y) q s ∧ Latch.acts y v.time v.pos q s := by
  have a := Channel.reload (received h d) cs s
  have b := physical a []
  rw [offset,Int.zero_add] at b
  exact ⟨a,b⟩

theorem sourceCells (p : Port) (d : Nat) (x : Row) (cs : List Cell) (s : Bool)
    (j : Int) (l : 0<j) :
    let y := splice p d x cs s
    ray y p.time (distance p d+↑p.pos+j)=p.atRow x j := by
  dsimp only [splice]
  rw [Int.add_assoc,Port.atRow,shift]
  exact Channel.same (path p d) cs s x _ _
    (by change 2*↑p.time<distance p d+_;have g := far p d;omega)

theorem live {p : Port} {x : Row} (h : record (p.atRow x))
    (d : Nat) (cs : List Cell) (s : Bool) :
    let y := splice p d x cs s
    let u := shift (ray y p.time) (distance p d+↑p.pos)
    let q := High.answer u
    let v := (path p d).next cs
    report y (tick p d+88) q ∧ Latch.acts y v.time v.pos (eval q cs) s := by
  have a : High.answer (shift (ray (splice p d x cs s) p.time) (distance p d+↑p.pos))=
      High.answer (p.atRow x) := by
    simp only [High.answer,shift]
    rw [sourceCells _ _ _ _ _ 109 (by decide),sourceCells _ _ _ _ _ 110 (by decide),
      sourceCells _ _ _ _ _ 111 (by decide),sourceCells _ _ _ _ _ 112 (by decide),
      sourceCells _ _ _ _ _ 113 (by decide)]
  dsimp only
  rw [a]
  exact ⟨signal h d cs s,(resume h d cs s).2⟩

def move (p : Port) (m : Nat) : Port :=
  ⟨p.time+5*m,p.pos+2*m,by have a := p.phase;omega⟩

theorem view (p : Port) (x : Row) (m : Nat) :
    (move p m).atRow x=Wake.view (p.atRow x) m := by
  funext j
  rw [Port.atRow,Wake.view,Port.atRow,translate,←Carrier.add,shift,shift,shift]
  simp only [move]
  congr 1
  omega

theorem generated {p : Port} {x : Row} {q s : Bool} (h : Latch.ready (p.atRow x) q s) :
    record ((move p (High.delay q s)).atRow x) := by
  rw [view]
  have a := High.generated h
  exact ⟨a.1,a.2.1⟩

theorem reset {p : Port} {x : Row} (h : Latch.ready (p.atRow x) false false)
    (d : Nat) (cs : List Cell) (s : Bool) :
    let v := move p 108
    let y := splice v d x cs s
    let q := High.answer (Wake.view (p.atRow x) 108)
    Latch.ready (((path v d).next cs).atRow y) (eval q cs) s := by
  have g : record ((move p 108).atRow x) := by rw [view];exact High.origin h
  have l := (resume g d cs s).1
  rw [view] at l
  exact l

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
