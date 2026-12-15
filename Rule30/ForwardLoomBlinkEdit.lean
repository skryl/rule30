import Rule30.ForwardLoomBlinkPort

/-! Two independent single-cell vetoes, one before and one after
the physical transition. A second intervention can reverse the
first one without changing the entire upper continuation. -/
namespace Rule30.ForwardLoom.Blink
open Scale (detector)
open Balance (Station)

def alter (x : Row) (r : Int) : Row := fun i => if i=r then !(x i) else x i

theorem difference (x : Row) (r i : Int) : alter x r i≠x i ↔ i=r := by
  by_cases h : i=r <;> simp [alter,h]

variable {t : Nat} {x y : Row}

theorem openPin (g : ∀i<(stage t).point,y i=release t x i) :
    Balance.Setup y (stage t).tape (stage t).threshold := by
  have h : y=Balance.board y (stage t).tape (stage t).threshold := by
    funext i
    by_cases u : i<(stage t).point
    · rw [g i u,receiver,Balance.below _ y _ _ u]
    exact (Balance.above _ _ _ (Int.le_of_not_gt u)).symm
  rw [h]
  exact Balance.ready ..

theorem after (g : ∀i<(stage t).point,y i=release t x i) :
    detector.eventually y ↔ y (stage t).point=false := by
  constructor
  · rintro ⟨u,f⟩
    exact ((late (openPin g) u).mp f).2
  intro h
  exact ⟨_,(late (openPin g) _).mpr ⟨rfl,h⟩⟩

theorem gate (g : ∀i<site t-1,y i=touch t x i) :
    ∀i<(stage t).point,step y i=release t x i := by
  intro i hi
  have e : site t-1=(stage t).point := by rw [site];omega
  change step y i=step (touch t x) i
  rw [step,step,g _ (by omega),g _ (by omega)]
  by_cases a : i+1<site t-1
  · rw [g _ a]
  rw [show i=site t-2 by omega,(pinned t x).1,localRule,localRule]
  simp

theorem before (g : ∀i<site t,y i=touch t x i) :
    detector.eventually y ↔ y (site t)=true := by
  have h := gate (t:=t) (x:=x) (y:=y) (fun i hi => g i (by omega))
  have a : step y (stage t).point=(!y (site t)) := by
    rw [show (stage t).point=site t-1 by rw [site];omega,step,
      show site t-1-1=site t-2 by omega,Int.sub_add_cancel,g _ (by omega),g _ (by omega),
      (pinned t x).1,(pinned t x).2.1,localRule]
    simp
  have z : ¬detector.fires y := by
    intro f
    have e : detector.fires (touch t x) := by
      intro i
      have u : i.val<65 := i.isLt
      have w : 0<site t := by
        have b := (stage t).far
        unfold site Station.point Scale.pin
        omega
      have v : detector.start+↑i.val<site t := by change (-64:Int)+↑i.val<site t;omega
      rw [←g _ v]
      exact f i
    have l := (time t x t).mp e
    unfold clocked at l
    omega
  have q := after h
  rw [a,Bool.not_eq_false'] at q
  rw [←q]
  constructor
  · rintro ⟨u,f⟩
    cases u
    · exact False.elim (z f)
    rename_i u
    exact ⟨u,by rw [Nat.add_comm,run_add] at f;exact f⟩
  rintro ⟨u,f⟩
  exact ⟨1+u,by rw [run_add];exact f⟩

theorem interventions (t : Nat) (x : Row) :
    let y := alter (touch t x) (site t)
    let z := alter (release t x) (stage t).point
    let w := alter (step y) (stage t).point
    (detector.eventually y ↔ touch t x (site t)=false) ∧
    (detector.eventually z ↔ touch t x (site t)=false) ∧
    (detector.eventually w ↔ touch t x (site t)=true) := by
  let y := alter (touch t x) (site t)
  have h : ∀i<site t,y i=touch t x i := fun _ l => if_neg (by omega)
  have k := gate (t:=t) (x:=x) (y:=y) (fun i hi => h i (by omega))
  refine ⟨(before h).trans ?_,(after (t:=t) (x:=x) (y:=alter (release t x) (stage t).point)
    (fun _ l => if_neg (by omega))).trans ?_,(after (t:=t) (x:=x)
      (y:=alter (step y) (stage t).point) (fun i l => by rw [alter,if_neg (by omega),k i l])).trans ?_⟩
  · simp [y,alter]
  · simp [alter,delivered]
  rw [alter,if_pos rfl,show (stage t).point=site t-1 by rw [site];omega,
    step,show site t-1-1=site t-2 by omega,Int.sub_add_cancel,h _ (by omega),h _ (by omega),
    (pinned t x).1,(pinned t x).2.1]
  simp [y,alter,localRule]

end Rule30.ForwardLoom.Blink
