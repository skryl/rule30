import Rule30.TwoReachHighSparse

/-!
Effective finite installation on the common rotation background.
The three enabled commands are translates of one unary position.
-/
namespace Rule30.Two.Reach.High.Sparse
open First

theorem launch (t d j : Nat) :
    run (input t d) (39*j) (-18*(j:Int)-1)=true ↔
    j=20*d ∨ j=20*d+40*(t-1)+10 ∨ j=20*d+40*(t-1)+15 := by
  rw [input,Dense.launch,feed,decide_eq_true_eq]
  unfold first last late
  omega

theorem correspondence (t d n : Nat) (h : 0<t) :
    let u := Pair.atStart Feedback.table (Feedback.inlet t d) n
    sample t d n 7=flag t u.x ∧ sample t d n 4=flag t u.y := by
  by_cases e : n%2=0
  · rw [show n=2*(n/2) by omega,Feedback.inlet,Feedback.cycle _ _ (by omega)]
    dsimp only
    rw [(signal _ _ _).1,(signal _ _ _).2]
    simp only [Feedback.before,Feedback.a,flag,decide_eq_decide,last,late,first]
    omega
  rw [show n=2*(n/2)+1 by omega,Feedback.inlet,Feedback.turn _ _ (by omega)]
  dsimp only
  rw [(signal _ _ _).1,(signal _ _ _).2]
  simp only [Feedback.between,Feedback.b,flag,decide_eq_decide,last,late,first]
  omega

def radius (t d : Nat) := 939+633*(10*last t d+6)

theorem exterior (t d : Nat) : Resident.Exterior (input t d) (radius t d) := by
  have g : Resident.Silent (feed t d) (10*last t d+6) := by
    intro j hj
    have a := order t d
    rw [feed,decide_eq_false (by omega)]
  intro i hi
  have u := Resident.silent_tail g i hi
  rw [input,Dense.row,if_pos (by omega)]
  rw [Dense.row,if_pos (by omega)] at u
  exact u

def extent (t d : Nat) := Resident.reach (radius t d)

def install (t d : Nat) : Encoding :=
  Rule30.Two.Feedback.patch Rule30.Two.Feedback.period (fun _ => -↑(extent t d))
    (fun _ => extent t d+8) (fun _ => input t d)

theorem fits (t d : Nat) : (install t d).row []=input t d := by
  apply Rule30.Two.Feedback.patched
  · intro i hi
    change i < -↑(extent t d) at hi
    have e : radius t d≤extent t d := by unfold extent Resident.reach;omega
    rw [exterior t d i (by omega),Rule30.Two.Feedback.Five.Dwell.profile,
      if_pos (by unfold extent Resident.reach at hi;omega),
      Recurrent.ground,if_pos (by unfold extent Resident.reach at hi;omega)]
    simp only [Period.read,Rule30.Two.Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,extent,Resident.reach]
    congr 1
    unfold extent Resident.reach at hi
    omega
  intro i hi
  change -↑(extent t d)+↑(extent t d+8:Nat)≤i at hi
  rw [input,Dense.row,if_neg (by omega),if_neg (by omega)]

theorem size (t d : Nat) : ((install t d).data []).length=extent t d+8 ∧
    extent t d+8≤12238+188+939+633*(20*d+40*(t-1)+16) := by
  constructor
  · simp only [install,Rule30.Two.Feedback.patch,List.length_ofFn]
  unfold extent Resident.reach radius last late
  omega

end Rule30.Two.Reach.High.Sparse
