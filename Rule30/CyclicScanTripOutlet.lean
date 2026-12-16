import Rule30.CyclicScanTripPanel

/-! The final pair supplies its own veto and timing. A fixed outlet
translates it to one of three distinct five-state packets. The entire
instruction tape is independent of the two live values. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def select (i : Five.State) := tag (Twin.unpack i)
def device := Five.Device.map select
def outlet (b : Int) := Twin.enter.load (Dense.load device.tape (prep b))

theorem cost : device.tape.length=10 := Five.Device.cost_map _

variable {x y : Row} {b : Int} {z : Bits}

theorem finish (h : Five.Held x (Dense.load device.tape y) (Twin.take z)) :
    Five.Held (Twin.after x 130 (-60)) y (tag z) := by
  have g := device.run h
  rw [cost,show device.action=select from Five.Device.apply_map _,select,
    show Twin.unpack (Twin.take z)=z by exact Twin.restore z.1 z.2] at g
  have e : Recurrent.frame x 10=Twin.after x 130 (-60) := by
    funext i
    rw [Recurrent.frame,Twin.after,view]
    congr 1 <;> omega
  rwa [e] at g

theorem read (h : Twin.Station (view x (b+95)) (outlet b) z) :
    Entry (run x 148) b z := by
  have g := Twin.gather (y:=Dense.load device.tape (prep b)) h.1 h.2
  have u := finish (z:=z) g
  have e : Twin.after (Twin.after (view x (b+95)) 18 (-7)) 130 (-60)=
      view (run x 148) (b+28) := by
    funext i
    rw [Twin.combine,Twin.after,view_run,view,view,view]
    congr 1 <;> omega
  rw [e] at u
  exact u

theorem emit (h : Twin.Station (view x (b+95)) (outlet b) z) :
    Face (run x 164) b z := by
  have g := (read h).fire
  rwa [←run_add] at g

def source (b : Int) (k : Nat) := b+95+75*↑k

theorem shift (x : Row) (j : Int) (n : Nat) :
    Twin.atRound (view x j) n=view (run x (157*n)) (j+Twin.site n) := by
  funext i
  rw [Twin.atRound,Twin.after,view_run,view,view,view,Int.add_assoc]

def tape (b : Int) (p : Twin.Code) (n k : Nat) := Twin.stack p n (outlet b) k
def elapsed (k : Nat) := 157*k+164

variable {p : Twin.Code} {n k : Nat}

theorem terminal (h : Twin.Station (view x (source b k)) (tape b p n k) z) :
    Twin.Station (view (run x (157*k)) (b+95)) (outlet b) (Twin.eval p n z k) := by
  have g := Twin.Station.finite (p:=p) (n:=n) (k:=k) (y:=outlet b) h
  rwa [shift,show source b k+Twin.site k=b+95 by unfold source Twin.site;omega] at g

theorem runBoard (h : Twin.Station (view x (source b k)) (tape b p n k) z) :
    Face (run x (elapsed k)) b (Twin.eval p n z k) := by
  rw [elapsed,run_add]
  exact emit (terminal h)

end Rule30.CyclicScan.Trip
