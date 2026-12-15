import Rule30.ForwardWitness

/-!
There is one alarm, enabled continuously from the initial row.
The two right probes must be physically together on a zero.
While the front loads the header, the rear rides the source.
They first meet at the end of setup's first strobe, on a one.
-/
namespace Rule30.ForwardJoin
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (budget panel data code launch)
open Pulse (Word)
open CTS (Program)
open Tally (roll)

def signal (a b : Int) (x : Bool) := a=b ∧ x=false

def lead (d t : Nat) : Int :=
  if budget d 1≤t then -2 else if budget d 1≤t+1 then 0
  else (d:Int)+1-min d (t-roll d 1)

def Header (d : Nat) (x : Row) :=
  ∃ t, t≤budget d 1 ∧ signal (t+lead d t) (t-2) (frame x t (-2))

theorem move (d t : Nat) :
    let a := (t:Int)+lead d t
    let b := (t:Int)+1+lead d (t+1)
    (-1:Int)≤b-a ∧ b-a≤1 := by
  have := ForwardLocal.timely d
  unfold lead
  dsimp only
  repeat' first | split | omega

theorem column (d : Nat) (i : Fin (d+1)) :
    let t := roll d 1+i.val
    (t:Int)+lead d t=d+↑(roll d 1)+1 := by
  have := ForwardLocal.timely d
  dsimp only [lead]
  rw [if_neg (by omega),if_neg (by omega)]
  omega

theorem place (d t : Nat) (h : t≤budget d 1) : lead d t= -2 ↔ t=budget d 1 := by
  unfold lead
  repeat' first | split | omega

theorem entry (p : Program) (w : Word) :
    let d := (data p).length
    let x := (code p).row w
    frame x (budget d 1) (-2)=true ∧ frame x (budget d 1) (-3)=false := by
  let q := panel p
  have k := q.clock (launch 0 w) 1
  have j := ((q.blank ..).mp ((q.reset (launch 0 w+1) 0).mpr (by simp))).1
  dsimp only
  rw [Queue.encoded]
  change q.after (q.stream (launch 0 w)) 1 (-2)=true ∧ q.after (q.stream (launch 0 w)) 1 (-3)=false
  rw [k]
  exact ⟨j,ForwardLocal.third p _⟩

theorem safe (p : Program) (w : Word) :
    ¬Header (data p).length ((code p).row w) := by
  rintro ⟨t,h,e,z⟩
  have l := (place _ _ h).mp (by omega)
  subst t
  rw [(entry p w).1] at z
  contradiction

end Rule30.ForwardJoin
