import Rule30.TrackFrontRank

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

theorem reviewedAt (p : Int) (u v w : Bool) : review p u v w := by
  let k : Fin 143 := ⟨(p%143).toNat,by omega⟩
  have d : (↑k.val:Int)=p%143 := by dsimp [k];omega
  have g := reviewed k u v w
  have m (r : Int) : (↑k.val+r)%143=(p+r)%143 := by omega
  have z : (↑k.val:Int)%143=p%143 := by omega
  simp only [review,branch,descend,bit,cost,rank,Int.sub_eq_add_neg,Int.add_assoc,m,z] at g ⊢
  exact g

def clock (x : Row) (a p : Int) := rank p (x (a+1)) (x (a+2)) (x (a+3))

variable {x : Row} {a b p : Int}

theorem inspect (g : Edge x a p) (l : 16≤rate x a p) :
    clock x a p≤39 ∧ clock x a p+rate x a p≤58 ∧
    (clock x a p=0 → p%143=66 ∧ rate x a p=30) ∧
    (0<clock x a p → branch p (rate x a p) (clock x a p) (step x (a-1)) (step x a)
      (step x (a+1)) (step x (a+2))) := by
  have h := reviewedAt p (x (a+1)) (x (a+2)) (x (a+3))
  have u : x (a-2)=bit (p-2) := by rw [g.1 _ (by omega)];congr 1;omega
  have v : x (a-1)=bit (p-1) := by rw [g.1 _ (by omega)];congr 1;omega
  rw [step,step,step,step,
    show a-1-1=a-2 by omega,Int.sub_add_cancel,Int.add_sub_cancel,
    show a+1+1=a+2 by omega,show a+2-1=a+1 by omega,show a+2+1=a+3 by omega,
    u,v,Bool.eq_not_of_ne g.2]
  exact h l

theorem down (g : Edge x a p) (k : Edge (step x) b (p+39+(b-a)))
    (h : 16≤rate x a p) (m : 0<clock x a p) :
    clock (step x) b (p+39+(b-a))<clock x a p ∧
    rate x a p+2*(b-a+1).toNat=rate (step x) b (p+39+(b-a))+1 := by
  have t := (inspect g h).2.2.2 m
  unfold branch at t
  have e := k.2
  have l := g.lower k
  have ok (i : Int) (r : i<b) : step x i=bit (p+39+(i-a)) := by
    rw [k.1 _ r];congr 1;omega
  by_cases u : b=a-1
  · rw [u,show p+39+(a-1-a)=p+38 by omega] at e ⊢
    rw [if_pos e] at t
    unfold rate clock
    rw [Int.sub_add_cancel,show a-1+2=a+1 by omega,
      show a-1+3=a+2 by omega,show (a-1-a+1).toNat=0 by omega]
    exact t
  have z := ok (a-1) (by omega)
  rw [show p+39+(a-1-a)=p+38 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  by_cases v : b=a
  · rw [v,show p+39+(a-a)=p+39 by omega] at e ⊢
    rw [if_pos e] at t
    rw [show (a-a+1).toNat=1 by omega]
    exact t _
  have z := ok a (by omega)
  rw [show p+39+(a-a)=p+39 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  by_cases w : b=a+1
  · rw [w,show p+39+(a+1-a)=p+40 by omega] at e ⊢
    rw [if_pos e] at t
    unfold rate clock
    rw [show a+1+1=a+2 by omega,show (a+1-a+1).toNat=2 by omega]
    exact t _ _
  have z := ok (a+1) (by omega)
  rw [show p+39+(a+1-a)=p+40 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  by_cases y : b=a+2
  · rw [y,show p+39+(a+2-a)=p+41 by omega] at e ⊢
    rw [if_pos e] at t
    rw [show (a+2-a+1).toNat=3 by omega]
    exact t _ _ _
  have z := ok (a+2) (by omega)
  rw [show p+39+(a+2-a)=p+41 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  exact t.elim

end Rule30.TrackFront
