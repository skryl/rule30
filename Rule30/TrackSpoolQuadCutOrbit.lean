import Rule30.TrackSpoolQuadCutLine

/-! Re-center after an edit, use one further prefix return, and
read the appropriate physical predecessor. The edit itself is a
single cell on the ordinary, untranslated row. -/
namespace Rule30.TrackSpool.Quad.Cut
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1700000

def depth (v : Bool) := if v then 1 else 5
def age (v : Bool) (e : Nat) := date e + if v then 1 else 6
def wait (v : Bool) (e : Nat) := 30*2^e-depth v
def edit (x : Row) (t : Nat) (z : Int) (i : Nat) :=
  Window.setAt (run x t) (z-↑i+↑t) (!Cross.raw x t (z-↑i))
def shifted (x : Row) (t : Nat) (z : Int) (i : Nat) : Row :=
  fun j => edit x t z i (j+↑t)

variable {x y : Row} {z : Int} {e i j t n : Nat} {w : Word}

theorem elapsed (v : Bool) (e : Nat) : wait v e+depth v=30*2^e := by
  have := Nat.two_pow_pos e
  unfold wait depth;split <;> omega

theorem translated (x : Row) (t : Nat) (z : Int) (i n : Nat) (k : Int) :
    run (shifted x t z i) n k=run (edit x t z i) n (k+↑t) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 1 <;> congr 1 <;> omega

theorem eastern (f : Front.East x z) (v : Bool) (e i : Nat) :
    Front.East (shifted x (age v e) z i) z := by
  intro j h
  rw [shifted,edit,Window.setAt,if_neg (by omega),
    Window.downstream f _ _ (by omega),Pulse.travel,Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  have := Cross.later e
  unfold age date;split <;> omega

theorem frame (x : Row) (t : Nat) (z : Int) (n i : Nat) :
    Cross.view (shifted x t z i) 0 z n=hit (Cross.view x t z n) i := by
  have aux (k : Int) (m : Nat) (a : k-↑m=z-↑i) :
      Cross.view (shifted x t z i) 0 k n=hit (Cross.view x t k n) m := by
    induction n generalizing k m with
    | zero => cases m <;> rfl
    | succ n ih =>
      rw [Cross.view,Cross.view]
      cases m with
      | zero =>
        have eq (u : Int) (g : u<k) (r : Nat) :
            Cross.view (shifted x t z i) 0 u r=Cross.view x t u r := by
          induction r generalizing u with
          | zero => rfl
          | succ r ih =>
            rw [Cross.view,Cross.view,ih _ (by omega),Cross.raw,run,Int.natCast_zero,
              Int.add_zero,shifted,edit,Window.setAt,if_neg (by omega)]
            rfl
        rw [eq _ (by omega),Cross.raw,run,Int.natCast_zero,Int.add_zero,shifted,edit,
          Window.setAt,if_pos (by omega),show z-↑i=k by omega];rfl
      | succ m =>
        rw [ih (k-1) m (by omega),Cross.raw,run,Int.natCast_zero,Int.add_zero,shifted,edit,
          Window.setAt,if_neg (by omega)];rfl
  exact aux z i rfl

theorem original (f : Front.East x z) (h : Cross.view x 0 z w.length=w)
    (l : w.length≤e) (v : Bool) :
    Cross.view x (age v e) z w.length=before v east w := by
  have a : Cross.view x (Cross.time e+12) z w.length=w := (Cross.recalled f l).trans h
  cases v
  · rw [raw];exact a
  have b : Cross.border x (age true e) z 5=east.take 5 :=
    congrArg (List.take 5) (Cross.lead x z f e)
  have c := Cross.block x (age true e) z 5 w.length
  rw [b,show age true e+5=Cross.time e+12 from rfl,a] at c
  exact (congrArg Prod.snd c).symm

theorem boundary (f : Front.East y z) (v : Bool) (e : Nat) :
    Cross.border y (wait v e) z (depth v)=rows v east := by
  have l := Cross.later e
  have b := elapsed v e
  have h : wait v e=Cross.time e+(if v then 11 else 7) := by
    cases v <;> simp [depth] at b ⊢ <;> omega
  rw [h]
  cases v
  · exact congrArg (List.take 5) (Cross.lead y z f e)
  exact congrArg (List.take 1) (Cross.lead y z f e)

theorem repeatAt (f : Front.East x z) (h : Cross.view x 0 z w.length=w)
    (l : w.length≤e) (a : j<w.length) (v : Bool) (i : Nat) :
    let t := age v e
    let y := hit (before v east w) i
    (cross (rows v east) y).2[j]?=
      some (run (edit x t z i) (wait v e) (z-↑j+↑(t+wait v e:Nat))) := by
  intro t y
  let u := shifted x t z i
  have d : Front.East u z := eastern f _ _ _
  have b := Cross.block u (wait v e) z (depth v) w.length
  rw [boundary d,elapsed,←Cross.later,Cross.recalled d l] at b
  have k : Cross.view u 0 z w.length=y := by
    rw [show u=shifted x (age v e) z i from rfl,frame,original f h l]
  rw [k] at b
  rw [b]
  dsimp only
  rw [Cross.look _ _ _ _ _ a,Cross.raw,translated]
  congr 2 <;> omega

end Rule30.TrackSpool.Quad.Cut
