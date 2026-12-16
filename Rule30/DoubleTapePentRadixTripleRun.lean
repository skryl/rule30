import Rule30.DoubleTapePentRadixTripleTurn

/-! The three successive writes supply the three command words of
the next station visit. The last write is computed by a Boolean
operation on the first two. All statements hold after every return. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (first second third replace)
open Pair (bits digits)

abbrev Stream := Nat → Op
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

theorem installed {a b c : Bool} (g : Ready x p n (bits a b c)) :
    InputScan x p n a b c := by
  have h := g.scan
  rwa [(digits _ _ _).1,(digits _ _ _).2.1,(digits _ _ _).2.2] at h

theorem Ready.relay (g : Ready x p n i) :
    InputScan (run x period) p (n+1)
      (run x 64348 2402) (run x 66389 1460) (run x 68430 518) := by
  rw [g.round.outA.bit,g.round.outB.bit,g.round.outC.bit]
  exact installed g.next

theorem Ready.feedback (g : Ready x p n i) :
    run x 64348 2402=(((p n).mix && run x 60242 4289) ^^ run x 61269 3815 ^^ run x 63323 2863) ∧
    run x 66389 1460=(run x 62296 3341 ^^ run x 65364 1921) ∧
    run x 68430 518=(eval (p n).gate (run x 64348 2402) (run x 66389 1460) ^^ run x 67405 979) ∧
    run x (period+60242) 4289=run x 64348 2402 ∧
    run x (period+61269) 3815=run x 66389 1460 ∧
    run x (period+62296) 3341=run x 68430 518 := by
  have h := g.round.raw
  rw [run_add,run_add,run_add]
  have a := g.relay
  exact ⟨h.1,h.2.1,h.2.2,a.one.bit,a.two.bit,a.three.bit⟩

theorem Ready.physical (g : Ready x p n i) (k : Nat) :
    let r := orbit x k
    run r 63323 2863=(p (n+k)).u ∧ run r 65364 1921=(p (n+k)).v ∧
    run r 67405 979=(p (n+k)).w ∧
    InputScan (orbit x (k+1)) p (n+k+1)
      (run r 64348 2402) (run r 66389 1460) (run r 68430 518) := by
  have h := g.after k
  have u := h.round.inputs
  refine ⟨u.1,u.2.1,u.2.2,?_⟩
  rw [orbit,Nat.mul_succ,run_add]
  exact h.relay

theorem Ready.gate (g : Ready x p n i) (a b : Bool) :
    let z := putAB x a b
    run z 2041 518=emitC (p n).gate a b (p n).w ∧
    Ready (run z 3148) p (n+1) (result (p n) a b) ∧
    InputScan (run z 3148) p (n+1) a b (run z 2041 518) := by
  have h := (g.round.gate a b).2
  refine ⟨h.1,h.2,?_⟩
  rw [h.1]
  exact installed h.2

theorem Ready.write (g : Ready x p n i) (a b c : Bool) :
    let z := run (putABC x a b c) 1107
    Ready z p (n+1) (bits a b c) ∧ InputScan z p (n+1) a b c := by
  have h : Ready (run (putABC x a b c) 1107) p (n+1) (bits a b c) := g.round.write a b c
  exact ⟨h,installed h⟩

theorem Ready.report (g : Ready x p n i) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ value p n i k=4) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ value p n i k=4) :=
  ⟨Station.Ready.vertical g t,Station.Ready.spatial g t⟩

theorem installation {a d : Nat} (l : 0<d) (h : ∀k,a≤k → p (k+d)=p k) :
    ∃e : Encoding,∀w,Ready (e.row w) p 0 (Queue.input w) := by
  apply Station.periodic (n:=a) (s:=d)
  exact ⟨l,fun k u => congrArg control (h k u)⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple
