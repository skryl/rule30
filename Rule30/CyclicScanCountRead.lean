import Rule30.CyclicScanCountRecords

/-! The first scan reads each present pair from a fixed column. The next word is visible two ticks after each high-slot arrival. Subsequent scans use separate stationary columns. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Echo (Reading Motion sample dataAt blockAt observe initialDates blockDates
  startAt station tap)

def stopAt (n i : Nat) := 221*n+14076*i-5712

def head (k m : Nat) := startAt (-518) (10*(k*m))
def portAt (k m o : Nat) := station (-518) (10*(k*m)) o

def generated (e : Bool) (y : Motion) (k m : Nat) :=
  sample (fun i => blockAt e (y (tap (slots k m) (10*i)+2)) (head k m+2)) 0 m

def firstRead (y : Motion) (k m : Nat) : Reading :=
  let n := slots k m
  ⟨head k m,27,stopAt n (10*m),
   sample (fun i => dataAt (y 27) (center k m i+27)) 0 m,
   sample (fun i => initialDates y (head k m) (tap n (10*i))) 0 m⟩

def again (e : Bool) (y : Motion) (k m o : Nat) : Reading :=
  let n := slots k m
  let j := portAt k m o
  let t := Echo.fresh n o
  ⟨j,t,stopAt n (o+10*m),
   sample (fun i => blockAt e (y t) (center k m i+↑t)) 0 m,
   sample (fun i => blockDates e y j (Echo.arrival n o (10*i))) 0 m⟩

def readings (e : Bool) (y : Motion) (k m : Nat) : Nat → Reading
  | 0 => firstRead y k m
  | i+1 => again e y k m (10*((i+1)*m))

theorem initial (k : Nat) (w : Input) (e : Bool) :
    let y := motion k w
    let c := firstRead y k w.length
    c.tape=w.flatMap emit ∧ c.due.map (observe y c.site)=w.flatMap emit ∧
    generated e y k w.length=w.flatMap (result e) := by
  dsimp only [firstRead,generated]
  rw [Echo.sample.map]
  refine ⟨Echo.sample.read _ _ _ ?_,Echo.sample.read _ _ _ ?_,Echo.sample.read _ _ _ ?_⟩
  · intro u p v f
    exact ((recorded k w u p v f).written (by unfold Echo.limit;omega)).2.read
  all_goals
    intro u p v f
    have z := (recorded k w u p v f).first (t:=tap (slots k w.length) (10*u.length))
      (by unfold Echo.limit tap;omega) (by unfold tap;omega) e
    rw [center,Echo.rayAt,Int.sub_add_cancel] at z
    unfold head
  · exact z.1
  exact z.2

theorem repeatRead (k : Nat) (w : Input) (e : Bool) (o : Nat) (h : o≤10*(k*w.length)) :
    let y := motion k w
    let c := again e y k w.length o
    c.tape=w.flatMap (result e) ∧ c.due.map (observe y c.site)=w.flatMap (result e) := by
  dsimp only [again]
  rw [Echo.sample.map]
  refine ⟨Echo.sample.read _ _ _ ?_,Echo.sample.read _ _ _ ?_⟩
  · intro u p v f
    have z := (recorded k w u p v f).copy (Echo.fresh (slots k w.length) o)
      (by unfold Echo.fresh Echo.limit tap;omega) (by unfold Echo.fresh;omega)
    exact z.read e
  intro u p v f
  have z := (recorded k w u p v f).serial (t:=Echo.arrival (slots k w.length) o (10*u.length))
    (by unfold Echo.limit Echo.arrival tap;omega) (by unfold Echo.arrival tap;omega) e
  rw [center,Echo.location] at z
  exact z

end Rule30.CyclicScan.Count
