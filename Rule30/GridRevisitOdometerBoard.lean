import Rule30.GridRevisitOdometerGate
import Rule30.GridRevisitQuartCell
import Rule30.GridRevisitQuartAlarm

/-!
Finite input, blank exteriors and two raw pins. Run a finite Quart
prefix, add its actual final value to a literal population, and feed
the resulting delay to the growing register. The physical cutoff
depends on lengths, floors and the initial count, never on an orbit
result or a computed population.
-/
namespace Rule30.Grid.Revisit.Meter.Board
open HiddenTile
open Fir (view)
open Ruler (frame)
open Quart (Job State)
open Quart.Finite (legal eval)

abbrev Bits := List Bool

def elapsed : List Job → Nat
  | [] => 0
  | q::qs => Quart.Raw.duration q+elapsed qs

def install (y : Row) : List Job → Row
  | [] => y
  | q::qs => Quart.Raw.load q (install y qs)

def field (a : Nat) (w : Bits) :=
  Quart.Raw.unpack (Quart.send (Quart.beam w 0 (atBeat a)))

def ideal (a : Nat) (qs : List Job) (w : Bits) (s : State) :=
  Quart.Raw.seed (install (field a w) qs) s

def start (qs : List Job) (w : Bits) := elapsed qs+1425+714*w.length
def place (w : Bits) : Int := -970-114*↑w.length
def floor (a : Nat) (w : Bits) : Int := -34*(↑a+↑w.length+4)
def left (a : Nat) (qs : List Job) (w : Bits) :=
  place w+floor a w-↑(start qs w)
def row (a : Nat) (qs : List Job) (w : Bits) (s : State) : Row := fun i =>
  if i<left a qs w then false else ideal a qs w s i
def meter (x : Row) (qs : List Job) (w : Bits) :=
  view (run x (start qs w)) (place w)

def delay (qs : List Job) (w : Bits) (s : State) := w.count true+(eval s qs).val

variable {a : Nat} {qs : List Job} {w : Bits} {s : State} {x y : Row}

theorem before (h : legal s qs) (p : Quart.Raw.At x s (install y qs)) :
    Quart.Raw.At (run x (elapsed qs)) (eval s qs) y := by
  induction qs generalizing x s with
  | nil => exact p
  | cons q qs ih =>
    rw [install] at p
    rw [elapsed,eval,run_add]
    exact ih h.2 (p.advance h.1)

theorem ready (h : legal s qs) (a : Nat) (w : Bits) :
    Ready (meter (ideal a qs w s) qs w) a (delay qs w s) := by
  have b := before (y:=field a w) h (Quart.Raw.initial (install (field a w) qs) s)
  rw [field] at b
  have p := Quart.started (Quart.Raw.At.opened b)
  have q := Quart.measured p.1 p.2 (k:=0) (Nat.zero_le _)
  dsimp only at q
  rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,←run_add,
    Quart.view_add,Quart.view_add,
    show (-126:Int)+(-844+Quart.port w 0)=place w by
      unfold Quart.port Quart.atRay Quart.cut place;rw [Pace.length];omega,
    show elapsed qs+(273+(1152+Quart.cut w 0))=start qs w by unfold start Quart.cut;omega] at q
  exact ⟨q.2,q.1⟩

theorem exterior (a : Nat) (qs : List Job) (w : Bits) (s : State) (i : Int)
    (h : i<left a qs w ∨ 9≤i) : row a qs w s i=false := by
  rw [row]
  split
  · rfl
  rw [ideal,Quart.Raw.seed,if_neg (by omega),if_neg (by omega)]

theorem pins (a : Nat) (qs : List Job) (w : Bits) (s : State) :
    row a qs w s 6=s.val.testBit 1 ∧ row a qs w s 7=s.val.testBit 0 ∧
    ∀r i,i≠6 → i≠7 → row a qs w s i=row a qs w r i := by
  have u : left a qs w<0 := by unfold left place floor;omega
  have t := (Quart.Raw.initial (install (field a w) qs) s).read
  rw [row,row,if_neg (by omega),if_neg (by omega)]
  refine ⟨t.1,t.2,?_⟩
  intro r i l k
  rw [row,row]
  split
  · rfl
  rw [ideal,ideal,Quart.Raw.seed,Quart.Raw.seed]
  split
  · rfl
  split
  · have e := (by decide +kernel : ∀s r : State, ∀i : Fin 9,
        i.val≠6 → i.val≠7 → (Quart.Raw.bits s).testBit i=(Quart.Raw.bits r).testBit i)
    exact e s r ⟨i.toNat,by omega⟩ (by change i.toNat≠6;omega) (by change i.toNat≠7;omega)
  rfl

def reading (a : Nat) (qs : List Job) (w : Bits) (s : State) :=
  meter (row a qs w s) qs w

theorem reaches (a : Nat) (qs : List Job) (w : Bits) (s : State) (t : Nat)
    (i : Int) (l : floor a w≤i) :
    frame (reading a qs w s) t i=frame (meter (ideal a qs w s) qs w) t i := by
  apply Ruler.same (a:=floor a w) _ t _ l
  intro j h
  rw [reading,meter,meter,view,view]
  apply light_cone
  intro k lo _
  rw [row,if_neg (by unfold left;omega)]

theorem allDigits (h : legal s qs) (a : Nat) (w : Bits) {n : Nat} (l : n≤delay qs w s)
    (i : Int) (b : floor a w≤i) (c : i<0) :
    frame (reading a qs w s) (17*n) i=atBeat (a+n) i := by
  rw [reaches _ _ _ _ _ _ b]
  exact (ready h a w).beat l i c

theorem enough (qs : List Job) (w : Bits) (s : State) (a n : Nat) (l : n≤delay qs w s) :
    floor a w<leading (a+n) := by
  have q := List.count_le_length (a:=true) (l:=w)
  have k : (eval s qs).val<4 := (eval s qs).isLt
  unfold delay at l
  unfold floor leading
  omega

theorem active (h : legal s qs) (a : Nat) (w : Bits) {n : Nat} (l : n≤delay qs w s) :
    let x := reading a qs w s
    let y := frame x (17*n+7)
    let v := low (a+n)
    y (-5)=high v ∧ y (-4)=middle v ∧ y (-3)=(!last v) ∧
      frame x (17*n+12) (-5)=gate v (decide (n=delay qs w s)) := by
  dsimp only
  rw [reaches _ _ _ _ _ _ (by unfold floor;omega),
      reaches _ _ _ _ _ _ (by unfold floor;omega),
      reaches _ _ _ _ _ _ (by unfold floor;omega),
      reaches _ _ _ _ _ _ (by unfold floor;omega)]
  exact (ready h a w).direct l

end Rule30.Grid.Revisit.Meter.Board
