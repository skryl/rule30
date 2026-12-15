import Rule30.WatchHeadCanalBeatRail

/-! A silent western control advances by the ordinary Rule 30 step.
A 12-tick control loop uses the 138-cell exterior. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)

def West (x : Row) (r : Rail) := ∀ i : Nat,x (-↑i)=r i

variable {x : Row} {r : Rail} {c : Bool} {t : Nat}

theorem West.head (h : West x (shove r c)) : x 0=c := by
  simpa [shove,pairs] using h 0

theorem West.shift (h : West x (shove r c)) (e : ¬hit x 0) :
    West (Rule30.step x) r := by
  intro i
  rw [Rule30.step,show -↑i-(1:Int)= -↑(i+1:Nat) by omega,h,h]
  have v : localRule (shove r c (i+1)) (shove r c i) (pairs r (c,false) i).2=r i := by
    rw [shove,shove,pairs]
    change localRule (localRule (r i) _ _) _ _=r i
    cases pairs r (c,false) i with
    | mk a b => cases a <;> cases b <;> cases r i <;> rfl
  cases i with
  | zero =>
    change localRule (shove r c 1) c (x 1)=_
    change localRule _ c false=_ at v
    rw [hit,h.head,Int.zero_add] at e
    cases c <;> cases g : x 1 <;> simp_all [localRule]
  | succ j =>
    rw [show -↑(j+1:Nat)+(1:Int)= -↑j by omega,h]
    exact v

theorem restores (t : Nat) : shove (floor (t+1)) (clock t)=floor t := by
  have g (i : Nat) : pairs (floor (t+1)) (clock t,false) i=field t i := by
    induction i with
    | zero =>
      rw [pairs,field,column,clock]
      simp
    | succ j ih => rw [pairs,ih,back]
  exact funext fun i => congrArg Prod.fst (g i)

theorem West.tick (h : West x (floor t)) (e : ¬hit x 0) :
    West (Rule30.step x) (floor (t+1)) := by
  rw [←restores t] at h
  exact h.shift e

theorem West.current (h : West x (floor t)) : x 0=clock t := by
  rw [←restores t] at h
  exact h.head

theorem West.hold (h : West x (prepare (List.replicate 27 true++bs))) :
    Compare.Clear x 27 ∧ West (run x 27) (prepare bs) ∧ Packet.Has (run x 27) 1 6 42 := by
  let y : Row := fun i => if i≤0 then Gap.control (List.replicate 27 true) (-i).toNat else x i
  have p : Gap.West y (List.replicate 27 true++[]) := by
    intro i
    simp [y]
  have g := Gap.shield p

  have progress (t : Nat) (l : t≤27) :
      West (run x t) (prepare (List.replicate (27-t) true++bs)) ∧
      ∀ i : Int,0<i → run x t i=run y t i := by
    induction t with
    | zero => exact ⟨h,fun i q => by simp [y,run,Int.not_le.mpr q]⟩
    | succ t ih =>
      obtain ⟨w,e⟩ := ih (by omega)
      have v := (Gap.hold p (show t≤27 by omega)).2.1
      rw [show 27-t=27-(t+1)+1 by omega,List.replicate_succ,List.cons_append] at w v
      rw [prepare] at w
      refine ⟨w.shift (by simp [hit,w.head]),?_⟩
      intro i q
      have a : run x t (i-1)=run y t (i-1) := by
        by_cases k : i-1=0
        · rw [k,w.head,v.head]
        exact e _ (by omega)
      rw [run,run,Rule30.step,Rule30.step,a,e _ q,e _ (by omega)]
  obtain ⟨w,e⟩ := progress 27 (Nat.le_refl _)
  refine ⟨?_,w,fun i l => by rw [e _ (by omega)];exact g.2.2 i l⟩
  intro t l f
  have a := (progress t (by omega)).1
  rw [show 27-t=27-(t+1)+1 by omega,List.replicate_succ,List.cons_append,prepare] at a
  exact Bool.noConfusion (a.head.symm.trans ((atZero _).mp f).1)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
