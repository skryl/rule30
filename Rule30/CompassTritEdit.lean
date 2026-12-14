import Rule30.CompassTritPass

/-!
At the first return, reverse one cell in the decrementing run.
The two initial promotions are unchanged. The later scan now passes
the deciding address, excluding the earlier return. No subsequent
decoding of the altered row is assumed.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit.Panel
open Sweep (target)
open HeadContact (Reaches Stops)
open Ruler (frame)
variable (q : Panel)

def edit (d x : Nat) := Turn.flip (frame (q.row (left d x)) (q.last 0)) (q.tap (d+5))

theorem single (d x : Nat) :
    let y := frame (q.row (left d x)) (q.last 0)
    let r := q.tap (d+5)
    q.edit d x r=(!y r) ∧ (∀ i, i≠r → q.edit d x i=y i) ∧
      Rightmost (q.edit d x) (q.row (left d x+1)) r := by
  have p : frame (q.row (left d x)) (q.last 0)=q.row (left d x+1) := by
    rw [left,←(q.stages _ _).1,q.done]
    exact congrArg q.row (firstTwo ..).1
  have a := Turn.isolated (frame (q.row (left d x)) (q.last 0)) (q.tap (d+5))
  refine ⟨a.1,a.2,?_⟩
  rw [←p]
  exact ⟨by rw [edit,a.1];simp,fun i h => a.2 i (by omega)⟩

theorem bypass {d x : Nat} {y : Row}
    (a : Rightmost y (q.row (left d x+1)) (q.tap (d+5))) :
    let z := frame y (q.delay 1)
    let w := frame z (q.delay 2)
    Stops y q.source (q.distance 1) ∧ q.test y 1=true ∧
      Stops z q.source (q.distance 2) ∧ q.test z 2=true ∧
      w (q.tap (d+5))=false ∧ Reaches w q.source (q.distance (d+5)+1) := by
  obtain ⟨_,b,c⟩ := earlier d (2*rest x)
  have z := q.pass b.symm a
  have e := q.pass c.symm z
  have u := (fork d x).1
  change Rightmost _ (q.row (left d x+7)) (q.tap (d+5)) at e
  have v := e.1
  rw [(q.launch u).1] at v
  have g := q.stages d (2*rest x)
  exact ⟨q.sameStop b.symm a (q.decreasing (by omega)),
    (Chime.Panel.common a (q.decreasing (show 1+2<d+5 by omega)) _).trans g.2.1,
    q.sameStop c.symm z (q.decreasing (by omega)),
    (Chime.Panel.common z (q.decreasing (show 2+2<d+5 by omega)) _).trans g.2.2.1,
    Bool.eq_false_iff.mpr v,q.passing u e⟩

theorem denied (d x : Nat) {t : Nat} (v : t≤q.time (left d x+1)) :
    q.trace (q.edit d x) t=none := by
  obtain ⟨a,b,c,e,_,u⟩ := q.bypass (q.single d x).2.2
  have z := (q.stages d (2*rest x)).2.2.2.2
  have f := fork d x
  have m := q.outside f.1 f.2.2.2.1.symm
  change q.time (left d x+1)=q.delay 1+q.delay 2+q.time (left d x+7)+q.delay 2+q.delay 1 at z
  rw [z,m] at v
  rw [Sweep.Panel.observed q a,b,if_pos rfl]
  split
  · rw [Sweep.Panel.observed q c,e,if_pos rfl]
    split
    · rw [q.slow u (by omega)];rfl
    rfl
  rfl

end Rule30.Rotor.Front.Pair.Compass.Trit.Panel
