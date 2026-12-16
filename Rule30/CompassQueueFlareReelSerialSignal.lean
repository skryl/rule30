import Rule30.CompassQueueFlareReelSerialShield

/-!
Only the first high can change the signal. The detector never needs the chosen control
bits, their times, or the queue observer. At each control the only possible edit is the
cell that is about to become data for that pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t m k s p : Nat} {x : Int} {y z : Row}

theorem earlier (l : i≤k) (a : t<dateAt v.length i) :
    timeline v k t=timeline v i t := by
  induction k with
  | zero => rw [show i=0 by omega]
  | succ k ih =>
    by_cases e : i=k+1
    · rw [e]
    rw [timeline,if_pos (by unfold dateAt loadTime at *;omega),ih (by omega)]

theorem edit (a : i<v.length) :
    let t := dateAt v.length i
    let x := whereAt v.length i
    let y := timeline v i t
    trajectory v t=(if v[i] then Copy.flip y x else y) ∧
    y x=false ∧ trajectory v t x=v[i] := by
  dsimp only
  have m := margin a
  have h : timeline v i (dateAt v.length i) (whereAt v.length i)=false := by
    rw [whereAt,eastern v i _ (Int.le_refl _),clear (by unfold spot dateAt loadTime;unfold range at m;omega),Mill.Socket.orbit,
      same (j:=166) (by unfold spot slot dateAt loadTime;omega)];decide
  rw [trajectory,earlier (by omega : i+1≤v.length)
    (by unfold dateAt loadTime;omega : dateAt v.length i<dateAt v.length (i+1)),timeline,
    if_neg (by omega),Nat.sub_self,run,assign,List.getElem?_eq_getElem a,Option.getD_some]
  refine ⟨rfl,h,?_⟩
  cases v[i]
  · rw [if_neg (by decide),h]
  rw [if_pos rfl,Copy.flip,if_pos rfl,h];rfl

theorem west (h : true ∈ v) (t : Nat) (l : x≤117) :
    trajectory v t x=bit (38+x+39*↑t) := by
  obtain ⟨i,e⟩ := first h
  obtain ⟨a,_⟩ := e.1
  by_cases u : t<dateAt v.length i
  · have g := margin a
    rw [trajectory,earlier (by omega) u,untouched (by omega) e.2,
      clear (by unfold slot range at g;unfold dateAt loadTime at u;omega),Mill.Socket.orbit]
  have q := keep e a (by omega : dateAt v.length i≤t)
  have z := q.1 (x-barrier v.length i) (by unfold barrier wall spot slot;omega)
  rw [slide,Int.sub_add_cancel] at z
  rw [trajectory,z]
  exact same (by unfold barrier wall spot slot dateAt loadTime at *;omega)

theorem quiet (h : true ∈ v) : Quiet (beat v) := fun t => west h t (by decide)

theorem silent (a : true ∉ v) (t : Nat) : trajectory v t=run (ground v.length) t := by
  rw [trajectory]
  apply untouched (Nat.le_refl _)
  intro i h
  exact False.elim (a (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,h⟩))

theorem sounded (a : true ∉ v) : Hit (beat v) (due v.length) := by
  have g : beat v=trace (ground v.length) 2 := by
    funext t;rw [beat,silent a];rfl
  rw [g];exact Drift.Scan.signal _

theorem stopped (a : true ∉ v) : First (double (beat v)) (instant v.length (4*v.length)) := by
  rw [last];exact (sounded a).first

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
