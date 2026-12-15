import Rule30.CompassQueueBinarySynchrony

/-! A timetable on the same uninterrupted orbit. The first command
starts after a delay computed solely from the initial age and the
chosen slowdown. Every command starts at the same phase of B.
Recognition of these times is still an external operation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Synchrony
open Fast (Clock shape raw)
open Pulse (Word)
open Flare.Focus.Path (live state)

variable (c : Clock) (h B : Nat)

def date (n : Nat) := c.P*(advance c h (coef B (h+1))+factor h (coef B (h+1))*n)

theorem physical (n : Nat) : (aligned (c:=c) h B).row n=Ruler.frame c.x (date c h B n) :=
  row c h _ _

theorem elapsedTime (n : Nat) :
    date c h B n=date c h B 0+(aligned (c:=c) h B).P*n := by
  rw [date,date,Nat.mul_zero,Nat.add_zero,Nat.mul_add,←Nat.mul_assoc]
  rfl

theorem phase (o : B%2=1) (n : Nat) : date c h B n%B=date c h B 0%B := by
  rw [elapsedTime,Nat.add_mod,Nat.mod_eq_zero_of_dvd (alignedPeriod h B o _),
    Nat.add_zero,Nat.mod_mod]

theorem west {b p : Int} (d : Drift.West c.x b p) :
    Drift.West (aligned (c:=c) h B).x (b-2*↑(date c h B 0)) p := by
  rw [←(aligned (c:=c) h B).zero,physical]
  refine ⟨d.1,?_⟩
  intro i l
  rw [Ruler.frame,show i+p+↑(date c h B 0)=i+↑(date c h B 0)+p by omega]
  exact Drift.inherited d _ _ (by omega)

theorem east : ∀ i≥c.d,(aligned (c:=c) h B).x i=c.x i :=
  c.fixed _

variable {c} {prog : CTS.Program} {w : Word} {k : Nat}

/-- Addresses are in the original physical orbit. The whole comparison
applies at each live launch including all generated words. -/
theorem sample (e : c.E=age 0 w) (u : live prog w k)
    (r : Nat) (l : r≤k+h) :
    let n := elapsed prog w k
    run c.x (date c h B n) (c.tap r+↑(date c h B n)) =
      run c.x (c.P*n) (c.tap r+↑(c.P*n)) := by
  have a := retained h (coef B (h+1)) (reaches e u).2.1 _ l
  rw [tap] at a
  rw [←show aligned (c:=c) h B=clock c h (coef B (h+1)) from rfl,physical] at a
  exact a


theorem identical (n : Nat) (k : Nat) (m : Nat) (v : Word) :
    parse (aligned (c:=c) h B) m ((aligned (c:=c) h B).row n) k v =
      parse c m (c.row n) k v := by
  apply Bool.eq_iff_iff.mpr
  rw [parse,parse,Clock.test,Clock.test]
  rfl

theorem moveSame (g : Loaded c prog) (n d : Nat) :
    Move (aligned (c:=c) h B) (shape prog) ((aligned (c:=c) h B).row n) d ↔
    Move c (shape prog) (c.row n) d := by
  unfold Move
  simp only [identical,duration _ (loaded _ _ _ g),duration _ g]

theorem markedSame {p : Plan.Target} (g : Loaded c p.prog) (e : c.E=age 0 w) (m : Nat) :
    Report (aligned (c:=c) h B) (shape p.prog) p.mark.val m 0 ↔
    Report c (shape p.prog) p.mark.val m 0 :=
  (markedStep _ (p:=p) (loaded _ _ _ g) (start _ e) m).symm.trans
    (markedStep c (p:=p) g (start c e) m)

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Synchrony
