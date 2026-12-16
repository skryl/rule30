import Rule30.DoubleTapePentRadixPairTurn

/-! Arbitrarily many pairs of admissions. Both new digits and the
surviving old digit supply complete commands of the following scan.
The formula uses only physical readings from the current turn. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair
open Hub (first second third replace)

abbrev Stream := Nat → Data
def stream (p : Stream) : Station.Program := fun n => control (p n)
def Ready (x : Row) (p : Stream) (n : Nat) (i : Value) :=
  Station.Ready x (stream p) n i
def InputScan (x : Row) (p : Stream) (n : Nat) (a b c : Bool) :=
  Scan x (p n) (Station.deck (stream p) (n+1)) a b c
def value (p : Stream) (n : Nat) (i : Value) (k : Nat) :=
  state (Station.maps (stream p)) n i k

variable {x : Row} {p : Stream} {i : Value} {n : Nat}

theorem value_zero (p : Stream) (n : Nat) (i : Value) : value p n i 0=i := rfl

theorem value_succ (p : Stream) (n : Nat) (i : Value) (k : Nat) :
    value p n i (k+1)=advance (p (n+k)) (value p n i k) := rfl

theorem Ready.round (g : Ready x p n i) :
    Round x i (p n) (Station.deck (stream p) (n+1)) := by
  have h := Station.Ready.round (p:=stream p) (n:=n) (x:=x) (i:=i) g
  rw [show stream p n=control (p n) by rfl] at h
  exact h

theorem Ready.next (g : Ready x p n i) :
    Ready (run x period) p (n+1) (advance (p n) i) := Station.Ready.advance g

theorem Ready.after (g : Ready x p n i) (k : Nat) :
    Ready (orbit x k) p (n+k) (value p n i k) := Station.Ready.after g k

theorem Ready.scan (g : Ready x p n i) : InputScan x p n (first i) (second i) (third i) :=
  g.round.scan

theorem Ready.relay (g : Ready x p n i) :
    InputScan (run x period) p (n+1) (run x 63141 2951) (run x 65778 1742) (run x 68430 518) := by
  have h := g.next.scan
  rw [advance,store,(digits _ _ _).1,(digits _ _ _).2.1,(digits _ _ _).2.2] at h
  rw [g.round.scan.three.bit,g.round.outA.bit,g.round.outB.bit]
  exact h

theorem Ready.feedback (g : Ready x p n i) :
    run x 65778 1742=(run x 60489 4175 ^^ run x 61815 3563 ^^ run x 64493 2323) ∧
    run x 68430 518=(run x 63141 2951 ^^ run x 67145 1099) ∧
    run x (period+60489) 4175=run x 63141 2951 ∧
    run x (period+61815) 3563=run x 65778 1742 ∧
    run x (period+63141) 2951=run x 68430 518 := by
  have h := g.round.scan
  refine ⟨?_,?_,?_⟩
  · rw [g.round.outA.bit,h.one.bit,h.two.bit,g.round.inA.bit]
    rfl
  · rw [g.round.outB.bit,h.three.bit,g.round.inB.bit]
    rfl
  rw [run_add,run_add,run_add]
  have a := g.relay
  exact ⟨a.one.bit,a.two.bit,a.three.bit⟩

theorem Ready.physical (g : Ready x p n i) (k : Nat) :
    let r := orbit x k
    run r 64493 2323=(p (n+k)).1 ∧ run r 67145 1099=(p (n+k)).2 ∧
    InputScan (orbit x (k+1)) p (n+k+1)
      (run r 63141 2951) (run r 65778 1742) (run r 68430 518) := by
  have h := g.after k
  refine ⟨h.round.inA.bit,h.round.inB.bit,?_⟩
  rw [orbit,Nat.mul_succ,run_add]
  exact h.relay

theorem Ready.report (g : Ready x p n i) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ value p n i k=4) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ value p n i k=4) :=
  ⟨Station.Ready.vertical g t,Station.Ready.spatial g t⟩

theorem installation {a d : Nat} (l : 0<d) (h : ∀k,a≤k → p (k+d)=p k) :
    ∃e : Encoding,∀w,Ready (e.row w) p 0 (Queue.input w) := by
  apply Station.periodic (n:=a) (s:=d)
  exact ⟨l,fun k u => congrArg control (h k u)⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair
