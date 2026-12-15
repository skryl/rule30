import Rule30.TwoSixRailBoot

/-!
Raw letters have fixed spatial addresses. The last required address
bounds a sufficient window at every age. At the correct checkpoint,
and at every repetition of its raw prefix, this window already
contains the whole digit cone, even with an arbitrary continuation.
-/
namespace Rule30.Two.Six.Rail
open Ray (Table)
open Ray.Field (Board Calibrated)
open Log (history address)
open Ruler (frame)

def depth (w : List Bool) (j : Nat) := (14-(install w).tap j).toNat

theorem depth_bound (w : List Bool) (j : Nat) :
    depth w j≤(install w).width+2*2^j := by
  unfold depth
  rw [Board.tap,Ray.Fast.scan_eq]
  have h := (Odometer.first_spec ((install w).change j) ((install w).width+2*2^j)).1
  omega

variable {w v : List Bool} {t i j : Nat}

theorem Window.raw (h : Window (run (encoder.row w) t) v) (g : 10≤v.length)
    (l : depth w j<v.length) (b : i≤j) :
    (clip v).read i=((install w).after t).read i := by
  let s := (install w).after t
  have r : 14-↑v.length<s.tap i := by
    unfold s
    rw [(Rail.calibrated w).stable]
    unfold depth at l
    rcases Nat.eq_or_lt_of_le b with e|e
    · rw [e];omega
    have a := (Rail.calibrated w).rays.earlier e
    omega
  have u : ∀ k≥s.tap i,(clip v).row k=s.row k := fun k a => h.agree k (by omega)
  have x := Ruler.same u (1*2^i)
  have d := ((Rail.calibrated w).after t).rays i
  have z : (clip v).tap i=s.tap i := by
    apply Rightmost.unique ((h.calibrated g).rays i)
    constructor
    · rw [x _ (Int.le_refl _),u _ (Int.le_refl _)]
      exact d.1
    intro k y
    rw [x _ (by omega),u _ (by omega)]
    exact d.2 _ y
  rw [Board.read,z]
  exact u _ (Int.le_refl _)

variable {m : Nat} (p : Table m) (c : Ray.State m) (n : Nat)

def last := address (Ray.ROM.length m) (history p (Finite.initial c) n).length+2

def extent := 1+max (radius (Log.input p c).length)
  (max n (depth (Log.input p c) (last p c n)))

def repeatAt (d : Nat) := date p c n+2^(last p c n+1)*d

theorem extent_bound :
    extent p c n≤1+max n ((install (Log.input p c)).width+2^(last p c n+1)) := by
  have a := depth_bound (Log.input p c) (last p c n)
  rw [Nat.mul_comm 2 _,←Nat.pow_succ] at a
  simp only [extent,install,radius] at *
  generalize 2^(last p c n+1)=z at *
  omega

theorem raw (d : Nat) (h : Window (run (encoder.row (Log.input p c)) (repeatAt p c n d)) v)
    (g : extent p c n≤v.length) (i : Nat) (l : i≤last p c n) :
    (clip v).read i=((install (Log.input p c)).after (date p c n)).read i := by
  unfold extent at g
  rw [h.raw (by unfold radius at g;omega) (by omega : depth (Log.input p c) (last p c n)<v.length) l,
    repeatAt,←Log.after_add]
  exact Log.keep ((calibrated _).after _) (show i<last p c n+1 by omega) d

theorem stamped (d : Nat) (h : Window (run (encoder.row (Log.input p c)) (repeatAt p c n d)) v)
    (g : extent p c n≤v.length) :
    Pilot.Cone.Placed (Log.cell (clip v) (Ray.ROM.length m)) 0
      (history p (Finite.initial c) n++[7]) := by
  let xs := history p (Finite.initial c) n
  have f := held p c n
  intro j l
  have a : j≤xs.length := by
    rw [List.length_append,List.length_singleton] at l
    exact Nat.le_of_lt_succ l
  have z : Log.cell (clip v) (Ray.ROM.length m) j=
      Log.cell ((install (Log.input p c)).after (date p c n)) (Ray.ROM.length m) j := by
    unfold xs at a
    rw [Log.cell,Log.cell,raw p c n d h g _ (by unfold last address;omega),
      raw p c n d h g _ (by unfold last address;omega),
      raw p c n d h g _ (by unfold last address;omega)]
  rw [Nat.zero_add,z]
  rcases Nat.eq_or_lt_of_le a with rfl|b
  · rw [f.endAt,List.getElem_append_right (Nat.le_refl _)]
    simp only [xs,Nat.sub_self,List.getElem_cons_zero]
  rw [List.getElem_append_left b,f.word j b]

end Rule30.Two.Six.Rail
