import Rule30.CyclicScanTripCode

/-! One-site diagnostics on either generated data cell at any round.
Every later command is retained. The detector statements still include
all earlier ticks of the original history. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

theorem split (p : Twin.Code) (y : Row) (n m k : Nat) :
    Twin.stack p n y (m+k)=Twin.stack p n (Twin.stack p (n+m) y k) m := by
  induction m generalizing n with
  | zero => simp [Twin.stack]
  | succ m ih =>
    rw [show m+1+k=m+k+1 by omega,Twin.stack,ih,Twin.stack,
      show n+1+m=n+(m+1) by omega]

theorem amend {y : Nat → Row} {s n u t : Nat} {a v : Bool} {x : Row} {z : Bits}
    (r : Tempo.Delivery y s n v a) (h : s=u+t)
    (f : Face (run x t) (Tempo.station n) z) :
    Tempo.Delivery (Meter.splice y u x) s n z.1 z.2 := by
  subst s
  refine ⟨r.room,?_,by rw [Meter.splice.right];exact f.lower,?_,?_,?_⟩
  · intro i l
    by_cases g : i<u
    · rw [Meter.splice.left g];exact r.prior _ l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
    rw [Meter.splice.right]
    apply r.room.back _ (by omega)
    rw [←run_add,show j+(u+t-(u+j))=t by omega]
    exact f.lower
  · intro i
    rw [Nat.add_assoc,Meter.splice.right,Meter.splice.right,run_add]
  · rw [Meter.splice.right];exact f.packet
  rw [Meter.splice.right];exact f.lock

def tick (q m : Nat) := q+157*m
def pointAt (r q m k : Nat) := source (baseAt r q (m+k)) k

variable {r q m k : Nat} {x : Row} {p : Twin.Code} {z : Bits}

theorem intermediate (h : Live (run x q) r q (m+k) p z) :
    Twin.Station (view (run x (tick q m)) (pointAt r q m k))
      (tape (baseAt r q (m+k)) p m k) (Twin.eval p 0 z m) := by
  rw [Live,template,tape,split p _ 0 m k,Nat.zero_add] at h
  have g := Twin.Station.finite (p:=p) (n:=0) (k:=m) h
  rwa [shift,←run_add,show origin r q (m+k)+Twin.site m=pointAt r q m k by
    unfold origin pointAt source Twin.site;omega] at g

theorem change {w : Bits} {a : Row} (h : Live (run x q) r q (m+k) p z)
    (g : Twin.Station (view a (pointAt r q m k)) (tape (baseAt r q (m+k)) p m k) w) :
    let d := Twin.eval p m w k
    Tempo.Delivery (Meter.splice (run x) (tick q m) a)
      (q+elapsed (m+k)) (links r q (m+k)) d.1 d.2 := by
  exact amend (active h)
    (show q+elapsed (m+k)=tick q m+elapsed k by unfold tick elapsed;omega)
    (runBoard (p:=p) (k:=k) (n:=m) g)

def replace (x : Row) (r q m k : Nat) (j : Int) (u : Bool) :=
  Meter.splice (run x) (tick q m) (edit (run x (tick q m)) (pointAt r q m k+j) u)

theorem localEdit (x : Row) (j i : Int) (u : Bool) :
    view (edit x (j+i) u) j=edit (view x j) i u := by
  funext k
  simp [view,edit]

theorem adjust (h : Live (run x q) r q (m+k) p z) (u : Bool) :
    let w := Twin.eval p 0 z m
    let a := Twin.eval p m (u,w.2) k
    let b := Twin.eval p m (w.1,u) k
    Tempo.Delivery (replace x r q m k 10 u) (q+elapsed (m+k))
      (links r q (m+k)) a.1 a.2 ∧
    Tempo.Delivery (replace x r q m k 6 u) (q+elapsed (m+k))
      (links r q (m+k)) b.1 b.2 := by
  have g := intermediate h
  constructor
  · apply change (w:=(u,(Twin.eval p 0 z m).2)) h
    rw [localEdit]
    exact g.high u
  apply change (w:=((Twin.eval p 0 z m).1,u)) h
  rw [localEdit]
  exact g.low u

end Rule30.CyclicScan.Trip
