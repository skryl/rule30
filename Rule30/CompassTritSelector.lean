import Rule30.CompassTritRoute

/-!
One raw bit at a fixed third-scan launch distinguishes the arithmetic
choices. The date is the same for every width and every high value.
Only the address of the ray depends on the low register width.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit.Panel
open Gray (index)
open Sweep (target)
open Ruler (frame)
open HeadContact (Stops Reaches)
variable (q : Panel)

def start := q.last 0+q.delay 1+q.delay 2
def flag (x : Row) (d : Nat) := frame x q.start (q.tap (d+5))

theorem date : q.start=q.P*391 := by
  rw [start,Sweep.Panel.last,Sweep.Panel.delay,Sweep.Panel.delay,
    ←Nat.mul_add,←Nat.mul_add]
  rfl

theorem stages (d m : Nat) :
    let n := tape d m
    q.time n=q.last 0 ∧
      q.test (q.row (n+1)) 1=true ∧ q.test (q.row (n+3)) 2=true ∧
      frame (q.row n) q.start=q.row (n+7) ∧
      q.time (n+1)=q.delay 1+q.delay 2+q.time (n+7)+q.delay 2+q.delay 1 := by
  obtain ⟨a,b,c⟩ := earlier d m
  obtain ⟨e,u,v,_⟩ := firstTwo d m
  unfold step at e
  have r := q.outside a.symm (fires d m).symm
  refine ⟨r,((q.decision b.symm).2.trans (decide_eq_true u)),
    ((q.decision c.symm).2.trans (decide_eq_true v)),?_,?_⟩
  · rw [start,Ruler.add,Ruler.add,←r,q.done,e,q.enter b.symm,q.enter c.symm]
  rw [q.inside b.symm u,q.inside c.symm v]
  simp [Nat.add_assoc]

theorem launch {n j : Nat} (h : j=index n) :
    q.row n (q.tap j)=true ∧ q.row (n+2^j) (q.tap j)=false := by
  have a := (Chime.Panel.early q h _ (q.decreasing (by omega : j<j+1))).trans
    (Turn.Panel.launch q h).1
  refine ⟨a,?_⟩
  have b : q.delay j=q.P*(2^j*(33+16*j)) := by
    rw [Sweep.Panel.delay,Chime.middle,Nat.mul_comm (33+16*j)]
  rw [←q.enter h,b,Chime.Panel.row,Chime.Panel.offset,q.stride,
    decide_eq_true (by omega),Bool.xor_true]
  change (!q.row n (q.tap j))=false
  rw [a];rfl

theorem select (d x : Nat) :
    let a := q.row (left d x)
    let b := q.row (right d x)
    let k := d+5
    q.flag a d=true ∧ q.flag b d=false ∧
      Stops (frame a q.start) q.source (q.distance k) ∧
      Reaches (frame b q.start) q.source (q.distance k+1) ∧
      Stops (frame b q.start) q.source (q.distance (k+1)) ∧
      q.test (frame a q.start) k=false := by
  obtain ⟨u,v,f,e,_⟩ := fork d x
  have z := q.launch u
  have p : frame (q.row (left d x)) q.start=q.row (left d x+7) := (q.stages _ _).2.2.2.1
  have r : frame (q.row (right d x)) q.start=q.row (right d x+7) := (q.stages _ _).2.2.2.1
  have b := q.stop v
  have w := q.decreasing (show d+5<d+5+1 by omega)
  have g := (q.geometry (d+5)).2.1
  have h := (q.geometry (d+5+1)).2.1
  dsimp only
  rw [flag,flag,p,r,(q.decision u).2,e,decide_eq_false (by omega)]
  exact ⟨z.1,by rw [f];exact z.2,q.stop u,fun i a t => b.1 i a (by omega),b,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Trit.Panel
