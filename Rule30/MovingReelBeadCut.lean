import Rule30.MovingReelBeadField

/-!
At any interior gate a single replacement can choose the suffix
computation. The same conclusion holds with arbitrary higher cells.
-/
namespace Rule30.MovingReel.Bead
namespace Field
open Rotor.Front.Pair.Compass hiding clock
open Growth.Counter
open Line hiding periodic
open Line.Rates.Race
open Line.Rates.Race.Select
open Stop (detector)

variable {x y t : Nat} {b : Bool} {qs : List Pins} {s : Row}

theorem chartAt (e : t+qs.length=clock y) (a : t≤change (scale x))
    (z : Ready (run (rail y b) t) (number y) qs)
    (p : ∀k<point (number y) qs,s k=run (board x y b) t k) :
    ∃u,Chart x y t qs s u ∧ value u (number y) qs=s (point (number y) qs) := by
  let u : Row := fun k=>if k<point (number y) qs then run (rail y b) t k else s k
  refine ⟨u,⟨e,a,z.same (fun k l=>if_pos l),?_,?_⟩,if_neg (Int.lt_irrefl _)⟩
  · intro k l
    unfold u
    split
    · rename_i f
      rw [p _ f,ahead _ _ _ _ l]
    rfl
  intro k l
  rw [p _ (by unfold point Queue.Flare.terminal Queue.Flare.gate number clock;omega)]
  by_cases r : y≤x
  · exact initialLow r (by omega) l
  exact Select.below (.inl (by omega)) a l

theorem switch (e : t+qs.length=clock y) (a : t≤change (scale x))
    (z : Ready (run (rail y b) t) (number y) qs)
    (p : ∀k<point (number y) qs,s k=run (board x y b) t k) :
    (detector.eventually s ↔ y≤x ∧ eval qs (s (point (number y) qs))=false) ∧
    (detector.eventually s →
      detector.fires (run s (due (scale y)-t)) ∧
      ∀k<due (scale y)-t,¬detector.fires (run s k)) := by
  obtain ⟨u,c,w⟩ := chartAt e a z p
  rw [←w]
  exact ⟨alarm c,fun g=>send c ((alarm c).mp g).1 ((alarm c).mp g).2⟩

open Line.Rates (passes flip)

theorem pass (n : Nat) (qs : List Pins) (b : Bool) :
    eval (passes n++qs) b=eval qs b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [passes,List.replicate_succ,List.cons_append,eval]
    cases b <;> exact ih

def track (y t : Nat) := firstSite (commands y)-↑t

theorem gap {n d : Nat} (a : n≤x) (g : n<y) (l : d≤25)
    (e : t=clock n+1+d)
    (p : ∀k<track y t,s k=run (board x y b) t k) :
    (detector.eventually s ↔ y≤x ∧ spin (s (track y t)) (y-n-1)=false) ∧
    (detector.eventually s →
      detector.fires (run s (due (scale y)-t)) ∧
      ∀k<due (scale y)-t,¬detector.fires (run s k)) := by
  let qs := passes (25-d)++segments (y-n-1)
  have r := (wired (Nat.le_of_lt g) b).1
  have h : segments (y-n)=flip::(passes d++qs) := by
    have f : passes d++passes (25-d)=passes 25 := by
      rw [passes,passes,List.replicate_append_replicate,Nat.add_sub_of_le l];rfl
    rw [show y-n=1+(y-n-1) by omega,add,show segments 1=flip::passes 25 by rfl,
      List.cons_append,←f,List.append_assoc]
  rw [h] at r
  have k := (Ready.split (passes d) r.next).1
  rw [←run_add,←run_add,show (passes d).length=d by simp [passes],←Nat.add_assoc,←e] at k
  have len : t+qs.length=clock y := by
    unfold qs
    rw [List.length_append,size,show (passes (25-d)).length=25-d by simp [passes]]
    unfold clock at *
    omega
  have atPin : point (number y) qs=track y t := by
    rw [point,track,firstSite,Select.base,point,ticks];omega
  have bnd : t≤change (scale x) := by unfold change scale;unfold clock at e;omega
  have z := switch len bnd k (s:=s) (by rw [atPin];exact p)
  rw [atPin] at z
  unfold qs at z
  rw [pass,remaining] at z
  exact z

end Field
end Rule30.MovingReel.Bead
