import Rule30.LampStopShuttleInfluence

/-!
An earlier, non-returning view. The X high starts low both in the
moving frame and at its fixed physical site. Each of the four Y
highs starts with a fixed value in both frames. All four still have
fixed values in the moving frame at the X observation.
-/
namespace Rule30.LampStop.Shuttle.Fan
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

def age (e : Nat) := if e=0 then 0 else if e=1 then 1 else 54
def port (m k e : Nat) := anchor m k+↑(age e)
def bit (e : Nat) := if e=0 then 176 else if e=1 then 174 else 98
def pin (m k e : Nat) := port m k e+↑(bit e)
def pins (e : Nat) : List (Fin 206) :=
  if e=0 then [0,1,2,3,5,6,7,176] else
  if e=1 then [0,174,1,5,8,9,11,14] else
  [1,2,98,3,10,11,12,13,15,16,17,99,21,22,23,30,
   31,32,100,33,35,36,37,41,42,43,50,120,51,52,53,55,56,57,61,62]

def trace (f : Fin 206 → Bool) (e : Nat) :=
  let v := (pins e).map f
  if e=0 then v else Window.trim v
def slice (y : Row) (m k e : Nat) := trace (fun i => y (port m k e+↑i.val)) e
def pickup (y : Row) (m k e : Nat) : Nat → Word
  | 0 => []
  | n+1 => slice y m k e ++ pickup y m (k+1) e n
def projection (y : Row) (m l e : Nat) : Window.Config :=
  ⟨Weave.slot (y (port m 0 e+4)),pickup y m 0 e (2*(l+1))⟩

def frame (e : Nat) (b : Bool) := evolve (trit.command (command b)) (age e)

theorem distinct (e : Nat) : (pins e).Nodup ∧ (4:Fin 206)∉pins e := by
  unfold pins
  split <;> (try split) <;> decide +kernel

private theorem chart : ∀ e : Fin 3,∀ b : Bool,
    trace (fun i => (frame e.val b).testBit i.val) e.val=message e.val b ∧
    (frame e.val b).testBit 4=true ∧
    (frame e.val b).testBit (bit e.val)=b := by decide +kernel

variable {x : Row} {m k e : Nat} {w : Word} {b : Bool}

theorem ageBound (e : Nat) : age e≤60 := by
  unfold age;split <;> (try split) <;> decide

theorem observe (h : Has x (anchor m k) 326 (trit.command (command b))) (le : e≤2) :
    let y := run x (age e)
    slice y m k e=message e b ∧ y (port m k e+4)=true ∧ y (pin m k e)=b := by
  have u : Has (run x (age e)) (port m k e) 206 (frame e b) :=
    h.after _ (by have := ageBound e;omega)
  obtain ⟨a,c,d⟩ := chart ⟨e,by omega⟩ b
  dsimp only at *
  refine ⟨?_,(u 4 (by decide)).symm.trans c,(u (bit e) ?_).symm.trans d⟩
  · rw [slice,←a]
    exact congrArg (fun g => trace g e) (funext fun i => (u i.val i.isLt).symm)
  unfold bit;split <;> (try split) <;> decide

theorem read (h : Ready x m k w) (le : e≤2) :
    pickup (run x (age e)) m k e w.length=w.flatMap (message e) := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,pickup,(observe h.first le).1,ih h.rest,List.flatMap_cons]

theorem early (bs : Word) (h : Ready x m 0 (stream bs)) (e : Nat) (he : e≤2) :
    projection (run x (age e)) m bs.length e=Code.epoch (source bs) e := by
  have u := (observe h.first he).2.1
  rw [projection,u,←length,read h he]
  rcases show e=0 ∨ e=1 ∨ e=2 by omega with rfl|rfl|rfl
  · rfl
  · rw [first,primary,count]
    rfl
  rw [second,secondary,count]
  rfl

theorem recover (bs : Word) (j : Nat) (l : j<bs.length) (e : Nat) (he : e≤2)
    (i : Int) (h : Record.band (width bs.length) j i) :
    let m := width bs.length
    let y := run (code.row bs) (age e)
    y i=Record.atTime (age e) (y (pin m (2*j+3) e)) (i-Record.focus m j) := by
  have a := List.getElem?_eq_getElem l
  have d := ready bs _ _ (Record.ticketAt a)
  rw [Nat.zero_add] at d
  dsimp only
  rw [(observe d he).2.2]
  exact (Record.board bs.length).coded rfl a (ageBound _) h

end Rule30.LampStop.Shuttle.Fan
