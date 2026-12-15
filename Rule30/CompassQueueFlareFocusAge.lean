import Rule30.CompassQueueFlareFocusResult

/-! Calibrate from a single fixed origin. The tap location and its
polarity no longer depend on the incoming Queue word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Fast (Clock)
open Ruler (frame)
open Pulse (Word)
open CTS (Program)

variable (q : Clock) (e : Nat)

def age : Clock where
  x := q.row e
  d := q.d
  P := q.P
  E := e
  H := by
    intro i hi
    rw [Ruler.same (q.fixed e) _ _ hi,q.H _ hi,q.fixed e i hi]
  B := q.distance
  L j := by
    have s := (q.front e j).1
    rw [q.add] at s
    exact s

theorem aged (n : Nat) : (age q e).row n=q.row (e+n) := (q.add ..).symm

theorem location (j : Nat) : (age q e).tap j=q.tap j := by
  have g := (age q e).change j
  rw [aged] at g
  have f := q.front e j
  rcases Int.lt_trichotomy ((age q e).tap j) (q.tap j) with v|v|v
  · exact False.elim (f.1 (g.2 _ v))
  · exact v
  exact False.elim (g.1 (f.2 _ v))

def sense (j : Nat) := !(q.row (2^j) (q.tap (j+1)))

theorem polarity (j : Nat) : Key.polarity (age q e) j=sense q j := by
  rw [Key.polarity,aged,location,sense]
  have f : e+Key.reference (age q e) j=2^j+2^(j+2)*(e+1) :=
    (age q e).offset_age _ _
  rw [f,q.periodic _ _ _ _ (q.decrease _)]

theorem agedTable (w : Nat) : (age q e).table w (age q e).x=q.table w q.x := by
  unfold Clock.table
  congr 1
  funext i
  exact Ruler.same (q.fixed e) _ _ (by simp only [age];omega)

theorem agedLoaded {p : Program} (g : q.Loaded p) : (age q e).Loaded p :=
  (agedTable q e _).trans g

def facing (n j : Nat) := board (age q e) n j

theorem view (n j : Nat) (i : Int) (l : Key.tap (station (q.P*n))≤i) :
    run (facing q e n j) (q.P*n) i=
      q.row (e+n) (q.tap (j+1)+(i-Key.tap (station (q.P*n)))) := by
  rw [facing,←aged,Clock.row,Ruler.frame,retained _ _ _ _ _ (by
    change pos q n+↑(q.P*n:Nat)≤i
    unfold pos;omega)]
  unfold shift
  rw [location]
  change run (q.row e) (q.P*n) (i+(q.tap (j+1)-pos q n))=run (q.row e) (q.P*n) _
  congr 1
  simp only [pos,age]
  omega

theorem exchange (n j : Nat) :
    let t := q.P*n
    let a := Key.tap (station t)
    let x := run (facing q e n j) t
    let y := run (facing q (e+2^(j+1)) n j) t
    Copy.flip x a=y := by
  let t := q.P*n
  let a := Key.tap (station t)
  let x := run (facing q e n j) t
  let y := run (facing q (e+2^(j+1)) n j) t
  have k (u : Nat) : Key.Open (run (facing q u n j) t) (station t) (sense q j) := by
    rw [←polarity q u]
    exact opening ..
  have p : Key.Open x (station t) (sense q j) := k _
  have r : Key.Open y (station t) (sense q j) := k _
  have v := q.front (e+n) (j+1)
  change Copy.flip x a=y
  funext i
  rw [Copy.flip]
  by_cases z : i<a
  · rw [if_neg (by omega)]
    by_cases g : i<Key.address (station t)
    · rw [Key.base p _ g,Key.base r _ g]
    obtain ⟨d,rfl⟩ : ∃ d : Nat,i=Key.address (station t)+↑d :=
      ⟨(i-Key.address (station t)).toNat,by omega⟩
    have f : d<17 := by unfold a Key.tap at z;omega
    rw [←Center.word_bit x _ f,←Center.word_bit y _ f,p.2,r.2]
  have l : Key.tap (station (q.P*n))≤i := Int.le_of_not_gt z
  unfold x y t
  rw [view _ _ _ _ _ l,view _ _ _ _ _ l,
    show e+2^(j+1)+n=e+n+2^(j+1) by omega]
  split
  · rename_i g
    rw [g,show a=Key.tap (station (q.P*n)) from rfl,Int.sub_self,Int.add_zero]
    exact (Bool.eq_not_of_ne v.1).symm
  exact (v.2 _ (by unfold a t at *;omega)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
