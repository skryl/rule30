import Rule30.CyclicScanShuttleTurn

/-! Install a stream of finite sweeps. Each visit spends exactly its own
number of ticks. Logical inputs, intervening output rails and all later
visits remain on that orbit. The two editable sites never change address. -/
namespace Rule30.CyclicScan.Shuttle
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

abbrev Schedule := Nat → Card

def clock (f : Schedule) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => clock f n k+(f (n+k)).ticks

def state (f : Schedule) (n : Nat) (z : Bits) : Nat → Bits
  | 0 => z
  | k+1 => (f (n+k)).transform (state f n z k)

def build (f : Schedule) (n : Nat) (y : Row) : Nat → Row
  | 0 => y
  | k+1 => (f n).load (build f (n+1) y k)

def stock (f : Schedule) (n : Nat) : Row := fun i =>
  if i<0 then build f n (fun _ => false) (-i).toNat i else false

def seed (f : Schedule) (z : Bits) (e : Row) := Twin.attach (stock f 0) z e
def Live (x : Row) (f : Schedule) (n : Nat) (z : Bits) := Twin.Station x (stock f n) z

variable {x y : Row} {f : Schedule} {n k : Nat} {z : Bits}

theorem stable (f : Schedule) (n a d : Nat) (x y : Row) :
    Pins (build f n x a) (min a d) (build f n y d) := by
  induction a generalizing n d with
  | zero => intro i u l;omega
  | succ a ih =>
    cases d with
    | zero => intro i u l;omega
    | succ d =>
      rw [build,build]
      intro i u l
      have p := (f n).positive
      exact (f n).pins (ih (n+1) d) _ (by omega) l

theorem installed (f : Schedule) (n : Nat) :
    LeftEq (stock f n) ((f n).load (stock f (n+1))) := by
  intro i l
  rw [stock,if_pos l,show (-i).toNat=(-i).toNat-1+1 by omega,build]
  have c : Pins (build f (n+1) (fun _ => false) ((-i).toNat-1)) ((-i).toNat-1)
      (stock f (n+1)) := by
    intro j p q
    rw [stock,if_pos q]
    exact stable _ _ _ _ _ _ _ (by omega) q
  have p := (f n).positive
  exact (f n).pins c i (by omega) l

theorem Live.prepared (h : Live x f n z) :
    Twin.Station x ((f n).load (stock f (n+1))) z :=
  ⟨h.1.trans (installed _ _),h.2⟩

theorem Live.advance (h : Live x f n z) (k : Nat) :
    Live (run x (clock f n k)) f (n+k) (state f n z k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [clock,run_add,state,←Nat.add_assoc]
    exact (f (n+k)).returns ih.prepared

theorem launch (f : Schedule) (z : Bits) (e : Row) : Live (seed f z e) f 0 z :=
  Twin.mounted _ _ _

theorem continuous (f : Schedule) (z : Bits) (e : Row) (k : Nat) :
    Live (run (seed f z e) (clock f 0 k)) f k (state f 0 z k) := by
  have g := (launch f z e).advance k
  rwa [Nat.zero_add] at g

theorem observe (f : Schedule) (z : Bits) (e : Row) (k : Nat) :
    let r := run (seed f z e) (clock f 0 k)
    r 10=(state f 0 z k).1 ∧ r 6=(state f 0 z k).2 ∧ r 0=true ∧ r 8=true :=
  (continuous f z e k).2.atCells

theorem Live.assign (h : Live x f n z) (u : Bits) :
    Live (edit (edit x 10 u.1) 6 u.2) f n u :=
  (Twin.Station.high h u.1).low u.2

theorem resume (f : Schedule) (z u : Bits) (e : Row) (n k : Nat) :
    let r := run (seed f z e) (clock f 0 n)
    Live (run (edit (edit r 10 u.1) 6 u.2) (clock f n k)) f (n+k) (state f n u k) :=
  ((continuous f z e n).assign u).advance k

theorem Live.rails {p : Twin.Code} {m : Nat} (h : Live x f n z) (l : f n=sweep p m) :
    let y := run x (157*m+164)
    let j := Twin.site m-73
    let w := Twin.eval p 0 z m
    y j=(!w.1 && w.2) ∧ y (j+1)=(!w.1) ∧ y (j+2)=(!w.1 && !w.2) := by
  have g := h.prepared
  rw [l] at g
  have a := (rail (p:=p) (k:=m) (y:=stock f (n+1)) g).rails
  simpa only [after,view,Int.add_zero] using a

end Rule30.CyclicScan.Shuttle
