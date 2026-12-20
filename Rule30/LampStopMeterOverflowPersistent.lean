import Rule30.LampStopMeterOverflowStation
import Rule30.LampStopBorrowToggleContactPeriod
import Rule30.LampStopBorrowToggleContactArithmetic

/-!
One high result controls a fixed stationary register and all its
future READ marks. The same raw input can be propagated through
an arbitrarily long arithmetic operation. Every generated digit
in a tie acts as a fresh causal input to the same stationary probe.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow.Station
open LampStop.Borrow.Toggle
open Ruler (frame)
open HiddenTile.Restart (Past)
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

def signal (c : Choice) (k : Nat) := row c (Contact.script Contact.listen) k
def regular (c : Choice) (g : Write.Script) (k : Nat) := row c (Contact.script g) k

theorem east (c : Choice) (y : Row) (k : Nat) (i : Int) (l : 45<i) :
    row c y k (i+20)=row c y k i := by
  rw [row,mount,mount,if_neg (by omega),if_pos (by omega),
    if_neg (by omega),if_pos (by omega),wind,wind,phaseBit,phaseBit,
    show (i+20-(7+38)-1).toNat%20=(i-(7+38)-1).toNat%20 by omega]

theorem same (c : Choice) (y : Row) (k v : Nat) (i : Int) (a : i≠8) (b : i≠10) (d : i≠12) :
    row c y k i=row c y v i := independent _ _ _ _ _ _ a b d

theorem finite (c : Choice) (v : List Write.Op) (k : Nat) :
    Past (row c (Contact.program v) k) (-411-1152*↑v.length-4*↑c.ticks) := by
  intro i l
  rw [row,mount,if_pos (by omega)]
  exact (Contact.finite_west v).underneath (j:=7) (by omega) c.pilot c.ticks i l

theorem periodic (c : Choice) (g : Write.Script) {n p : Nat}
    (l : 0<p) (e : ∀k,n≤k → g (k+p)=g k) :
    ∃a q : Nat,0<q ∧ a+q≤3^(c.ticks+97+288*n+288*p) ∧ ∀k,
      (∀i : Int,i≤ -48-↑a → regular c g k (i-↑q)=regular c g 0 i) ∧
      ∀i : Int,45<i → regular c g k (i+20)=regular c g k i := by
  obtain ⟨a,q,h,u,s⟩ := (land c (Contact.script g) 0).periodic l e
  refine ⟨a,q,h,u,fun k => ⟨?_,east _ _ _⟩⟩
  intro i z
  exact (same c (Contact.script g) k 0 _ (by omega) (by omega) (by omega)).trans (s i z)

theorem joint (c : Choice) (g : Write.Script) (k : Nat) :
    let x := regular c g k
    Runs (axis x 7) k ∧
    (∀t,fires (frame (axis x 7) t) ↔ t%98304=0) ∧
    (∀n,run x (c.ticks+97+288*n) (-19)=Write.state g (sent c k) n) ∧
    (∀t,Probe.detector.fires (run x t) ↔
      ∃n,t=c.ticks+97+288*n+96 ∧ g n=.read ∧ Write.state g (sent c k) n=true) := by
  have a := (installed c 7 (Contact.launch (Contact.script g)) k).aligned
  have h := land c (Contact.script g) k
  exact ⟨a.runs,a.exact,h.live,h.infinite⟩

theorem persistent (c : Choice) (k t : Nat) :
    Probe.detector.fires (run (signal c k) t) ↔
      sent c k=true ∧ ∃n,t=c.ticks+97+288*n+96 :=
  (land c _ k).persistent t

theorem reversed (c : Choice) (k t : Nat) :
    Probe.detector.fires (run (trial c (Contact.script Contact.listen) k) t) ↔
      sent c k=false ∧ ∃n,t+5=c.ticks+97+288*n+96 := by
  rw [(flip c (Contact.script Contact.listen) k).persistent,Bool.not_eq_true']
  have d := duration c
  exact and_congr Iff.rfl (exists_congr fun n => by omega)

theorem compare (c : Choice) (k : Nat) (sub : Bool) (w a b : Nat)
    (l : a<2^w) (u : b<2^w) (t : Nat) :
    Probe.detector.fires (run (row c (Contact.compare sub w a b) k) t) ↔
      t=c.ticks+97+1152*w+96 ∧ Write.Arithmetic.flag sub w a b (sent c k) :=
  (land c _ k).test l u t

theorem tie (c : Choice) (k w a n : Nat) (l : n<w) (u : a<2^w) :
    let x := row c (Contact.compare true w a a) k
    run x (c.ticks+97+(1152*n+576)) (-19)=sent c k ∧
    run x (c.ticks+97+(1152*n+718)) (-10)=sent c k ∧
    ∀d t,Probe.detector.fires (run (Contact.intervene x c.ticks n d) t) ↔
      1152*n+718+t=1152*w+96 ∧ d=true :=
  (land c _ k).retains l u

end Rule30.Grid.Revisit.Visit.Three.Overflow.Station
