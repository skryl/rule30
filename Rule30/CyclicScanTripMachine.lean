import Rule30.CyclicScanTripOutlet

/-! Both physical outputs drive the same stationary receiver. All four
input pairs share the installation, clock, terminal gate and exterior.
The initial station can itself be generated at any prescribed tick. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def links (r q k : Nat) := Tempo.links r (q+elapsed k)
def baseAt (r q k : Nat) := Tempo.station (links r q k)
def origin (r q k : Nat) := source (baseAt r q k) k
def template (r q k : Nat) (p : Twin.Code) := tape (baseAt r q k) p 0 k
def mount (r q k : Nat) (p : Twin.Code) (z : Bits) (east : Row) :=
  view (Twin.attach (template r q k p) z east) (-origin r q k)
def seed (r k : Nat) (p : Twin.Code) := mount r 0 k p

def date (r q k : Nat) (a : Bool) :=
  q+elapsed k+Tempo.reach (links r q k) a+20

abbrev Live (x : Row) (r q k : Nat) (p : Twin.Code) (z : Bits) :=
  Twin.Station (view x (origin r q k)) (template r q k p) z

variable {x : Row} {r q k : Nat} {p : Twin.Code} {z : Bits}

theorem ready (r q k : Nat) (p : Twin.Code) (z : Bits) (e : Row) :
    Live (mount r q k p z e) r q k p z := by
  have h : view (mount r q k p z e) (origin r q k)=Twin.attach (template r q k p) z e := by
    funext i
    rw [mount,view,view,Int.neg_add_cancel_left]
  rw [Live,h]
  exact Twin.mounted _ _ _

theorem live (h : Live (run x q) r q k p z) :
    Face (run x (q+elapsed k)) (baseAt r q k) (Twin.eval p 0 z k) := by
  rw [run_add]
  exact runBoard (p:=p) (n:=0) (k:=k) h

theorem active (h : Live (run x q) r q k p z) :
    let w := Twin.eval p 0 z k
    Tempo.Delivery (run x) (q+elapsed k) (links r q k) w.1 w.2 :=
  (live h).route (Tempo.space r _)

theorem first (h : Live (run x q) r q k p z) (i : Nat) :
    let w := Twin.eval p 0 z k
    Meter.Thirteen.FirstAt (Meter.Thirteen.alarm (run x)) i ↔
      w.1=false ∧ i=date r q k w.2 :=
  (active h).verdict.2.1 i

theorem later (r q k : Nat) : date r q k false=date r q k true+13 := by
  unfold date Tempo.reach Tempo.delay
  simp
  omega

theorem silent (h : Live (run x q) r q k p z) (l : (Twin.eval p 0 z k).1=true) :
    Tempo.Quiet (run x) := by
  have g := active h
  dsimp only at g
  rw [l] at g
  exact g.quiet

theorem installed (r k : Nat) (p : Twin.Code) (z : Bits) (e : Row) :
    Live (run (seed r k p z e) 0) r 0 k p z := ready _ _ _ _ _ _

theorem report (r k : Nat) (p : Twin.Code) (z : Bits) (e : Row) (i : Nat) :
    let w := Twin.eval p 0 z k
    Meter.Thirteen.FirstAt (Meter.Thirteen.alarm (run (seed r k p z e))) i ↔
      w.1=false ∧ i=date r 0 k w.2 :=
  first (installed r k p z e) i

theorem decision (h : Live (run x q) r q k p z) :
    let b := baseAt r q k
    let w := Twin.eval p 0 z k
    let t := q+157*k
    run x t (b+105)=w.1 ∧ run x t (b+101)=w.2 ∧
    Entry (run x (t+148)) b w ∧
    run x (t+164) (b+22)=(!w.1 && w.2) ∧ run x (t+164) (b+23)=(!w.1) ∧
    run x (t+164) (b+24)=(!w.1 && !w.2) := by
  dsimp only
  have m := terminal (b:=baseAt r q k) (p:=p) (n:=0) (k:=k) h
  rw [←run_add] at m
  obtain ⟨a,b,_⟩ := m.2.atCells
  rw [view,show baseAt r q k+95+10=baseAt r q k+105 by omega] at a
  rw [view,show baseAt r q k+95+6=baseAt r q k+101 by omega] at b
  rw [run_add x (q+157*k) 148,run_add x (q+157*k) 164]
  exact ⟨a,b,read m,(emit m).rails⟩

end Rule30.CyclicScan.Trip
