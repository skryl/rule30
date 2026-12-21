import Rule30.GridRevisitMajorityHigherShiftStoreTurnExit
import Rule30.GridRevisitMajorityHigherShiftWordDock

/-!
An oscillator, a moving word scan and a serial program compute the
choice bit. The same interface admits either perpetual motion or a
finite number of register steps followed by another program and
the fixed all-time detector.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn.Beacon
open Diagonal (Tape)
open LampStop.Borrow.Landing (Boundary wire)
open LampStop.Borrow.Script (Job ticks)
open Rule30.Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
open Word (Line)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false

def elapsed (t r : Nat) (w : List Bool) (q : List Job) :=
  t+Word.duration r w+ticks q
def source (F : Device) (r : Nat) (w : List Bool) (q : List Job) (p : Int) (f : Tape) :=
  F (Word.image r w (Store.supply q f)) (p+↑(ticks q)+↑(Word.duration r w))

variable {x : Row} {p : Int} {t s k : Nat} {a b c : Bool} {F : Device} {v : List Job}

theorem received (h : Offers F t c) (r : Nat) (w : List Bool) (q : List Job) (p : Int) (f : Tape) :
    Line (run (source F r w q p f) (elapsed t r w q)) p (false,answer c w q) f := by
  have u := runScript (Word.Route.endAt (h (p+↑(ticks q)+↑(Word.duration r w)) r w (Store.supply q f)))
  rw [Int.add_sub_cancel,Int.add_sub_cancel,←run_add,←run_add,←Nat.add_assoc] at u
  exact u

theorem cycle (h : Offers F t c) (r : Nat) (w : List Bool) (q : List Job) (p : Int)
    (a b : Bool) :
    let y := source F r w q p (program a b supply)
    let g := answer c w q
    let u := elapsed t r w q
    Choice (run y (u+15)) (p-15) a b g supply ∧
      Live (run y (u+21)) (p-21) (number a (signed a b g)) := by
  have d := received h r w q p (program a b supply)
  dsimp only
  rw [run_add _ _ 15,run_add _ _ 21]
  exact ⟨issue d,forever d⟩

theorem background (h : Line (run x t) p (false,c) (program a b supply)) :
    Diagonal.Packets.Spatial.Repeats x (p-65-t) (2^(2*(t+34))) := by
  have u := forever h
  have v := u.next
  unfold Live at u v
  apply Diagonal.Packets.Spatial.Determined.repeats
  apply Diagonal.Packets.Spatial.determines (d:=22) (s:=t+21) (t:=t+34) (by decide) (by omega)
  intro i e
  have z := Diagonal.Packets.read_equal (v.stock.trans u.stock.symm) (i+↑(t+34:Nat)) (by omega)
  rw [←run_add,←run_add,←run_add,
    show i+↑(t+34:Nat)-(p-21-9-1)+(p-21-1)=i+22+↑(t+21:Nat) by omega] at z
  exact z

def deadline (s k : Nat) (v : List Job) := s+duration k+(ticks v+1)
def place (s k : Nat) (v : List Job) := Dock.port (deadline s k v)+↑(ticks v)+↑(distance k)
def plan (s k : Nat) (v : List Job) (a b : Bool) :=
  route a b k (wire (deadline s k v) (LampStop.Borrow.Script.code v))
def Armed (x : Row) (s k : Nat) (v : List Job) (a b c : Bool) :=
  Line (run x s) (place s k v) (false,c) (plan s k v a b)

theorem reached (h : Armed x s k v a b c) :
    Boundary x (deadline s k v) (deadline s k v) (LampStop.Borrow.Script.value (out a b c k) v) := by
  have z := deliver h
  rw [←run_add,place,Int.add_sub_cancel] at z
  exact Word.before ((Word.plan z).reached rfl)

theorem detects (h : Armed x s k v a b c) (n : Nat) :
    detector.fires (run x n) ↔ n=Dock.date (deadline s k v) ∧
      LampStop.Borrow.Script.value (out a b c k) v=true :=
  (reached h).detect (k:=0) rfl n

theorem repair (h : Armed x s k v a b c) (n : Nat) :
    let T := s+15
    let i := place s k v-11
    run x T i=c ∧
      (detector.fires (run (toggle (run x T) i) n) ↔
        n+T=Dock.date (deadline s k v) ∧
          LampStop.Borrow.Script.value (out a b c k ^^ a) v=true) := by
  have z := compare h
  rw [←run_add] at z
  dsimp only
  refine ⟨?_,?_⟩
  · rw [run_add];exact (diagnostic h).1
  have d := (Word.plan z).reached (by rw [place];omega)
  apply (Word.before d).detect
  unfold deadline duration
  omega

def row (F : Device) (t r : Nat) (w : List Bool) (q : List Job) (a b : Bool)
    (k : Nat) (v : List Job) :=
  let s := elapsed t r w q
  source F r w q (place s k v) (plan s k v a b)

theorem attach (h : Offers F t c) (r : Nat) (w : List Bool) (q : List Job)
    (a b : Bool) (k : Nat) (v : List Job) :
    Armed (row F t r w q a b k v) (elapsed t r w q) k v a b (answer c w q) :=
  received h r w q _ _

theorem allTime (h : Offers F t c) (r : Nat) (w : List Bool) (q : List Job)
    (a b : Bool) (k : Nat) (v : List Job) :
    let y := row F t r w q a b k v
    let d := deadline (elapsed t r w q) k v
    Past y (LampStop.Borrow.Landing.limit d d) ∧
      ∀n,detector.fires (run y n) ↔ n=Dock.date d ∧
        LampStop.Borrow.Script.value (out a b (answer c w q) k) v=true := by
  have u := attach h r w q a b k v
  exact ⟨(reached u).past,detects u⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn.Beacon
