import Rule30.CompassGrowthCounterWaveWall

/-!
Agreement of the entire higher half at the wall time forces
agreement at every earlier tick too. In particular, the inverse
preparation introduces no change in the moving counter data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Ruler (frame same add)

theorem reverse_high {x z : Row} {t : Nat} {a b : Int}
    (hi : ∀ i>b,x i=z i) (h : ∀ i≥a, frame x t i=frame z t i) :
    ∀ i≥a, x i=z i := by
  have agree (k : Nat) : ∀ i≥a, b<i+↑k → x i=z i := by
    induction k with
    | zero => intro i _ u;exact hi i (by omega)
    | succ k ih =>
      intro i l u
      by_cases e : x i=z i
      · exact e
      have f : Rightmost x z i := ⟨e,fun r hr => ih r (by omega) (by omega)⟩
      exact False.elim ((Ruler.front f t).1 (h i l))
  intro i l
  exact agree (b-i+1).toNat i l (by omega)

variable (x y : Nat)

def view (t : Nat) (z : Row) := PhaseReader.atSite z (offset x y+↑t)
def onRay (t : Nat) := view x y t (run (seed x y) t)

theorem installed_rays :
    let q := layout (x+y)
    ∀ i≥q.aux 0, PhaseReader.atSite (seed x y) (offset x y) i=later q y (beginAt q x) i := by
  let q := layout (x+y)
  have blank := Pulse.dark (x:=Rule30.Counter.one) (j:=0)
    (fun i hi => by simp [Rule30.Counter.one,show i≠0 by omega])
    (time q (y+1) (beginAt q x))
  apply reverse_high (t:=delay x y) (b:=1)
  · intro i hi
    rw [PhaseReader.atSite,(restored x y).2 _ (by omega)]
    exact (blank.2 _ (by omega)).symm
  intro i hi
  rw [frame,PhaseReader.shift,(restored x y).1,
    show offset x y+(i+↑(delay x y))=edge x y+i by unfold offset;omega,high x y _ hi]
  change result q y i=frame (later q y (beginAt q x)) (2*y+lag q) i
  rw [add,launch q y x rfl];rfl

theorem preserved (t : Nat) :
    let q := layout (x+y)
    ∀ i≥q.aux 0, onRay x y t i=frame (later q y (beginAt q x)) t i := by
  dsimp only
  intro i hi
  have h := same (installed_rays x y) t i hi
  rw [frame,PhaseReader.shift] at h
  rw [onRay,view,PhaseReader.atSite,
    show offset x y+↑t+i=offset x y+(i+↑t) by omega]
  exact h

theorem written :
    let q := layout (x+y)
    let t := 2*y
    let z := onRay x y t
    let a := q.aux 0
    Live q z false (q.finish 0) ∧ Pulse.Path z a (tip q) true ∧ z a=odd y ∧
      frame z (lag q) a=(!odd y) ∧
      run (seed x y) (delay x y) (target x y)=frame z (lag q) a := by
  let q := layout (x+y)
  let z := onRay x y (2*y)
  have h : ∀ i≥q.aux 0, z i=later q y (last q) i := by
    intro i hi
    rw [show z=onRay x y (2*y) from rfl,preserved x y _ i hi,launch _ _ _ rfl]
  obtain ⟨u,p,b⟩ := marker q y
  have o := p.order
  have r : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
  have g : frame z (lag q) (q.aux 0)=(!odd y) :=
    (same h _ _ (Int.le_refl _)).trans (delivered q y).2
  have w : Pulse.Path z (q.aux 0) (tip q) true :=
    ⟨o,(h _ (by omega)).trans p.first,(h _ (by omega)).trans p.second,
      fun i l v => (h _ (by omega)).trans (p.gap i l v)⟩
  exact ⟨u.transfer (fun i hi => h _ (by omega)),w,
    (h _ (Int.le_refl _)).trans b,g,by rw [(restored x y).1,received];exact g.symm⟩

theorem aligned {p : Visit} (h : epoch x y≤time (layout (x+y)) y p) :
    let q := layout (x+y)
    ∀ i≥q.aux 0, sense q (onRay x y (elapsed x y p)) i=row q y p i := by
  let q := layout (x+y)
  apply sensed
  intro i hi
  rw [preserved x y _ i hi,later,row,←add,later,row,plus,plus]
  have a : time q y (beginAt q x)+elapsed x y p=time q y p := Nat.add_sub_of_le h
  rw [Nat.add_assoc,a]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
