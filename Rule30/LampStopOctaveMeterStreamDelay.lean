import Rule30.LampStopOctaveMeterStreamWindow

/-!
Changing only the observed sign delays the next event. Even the
largest possible speed-up over the remaining input cannot recover
the lost time before the checkerboard cuts off the alarm.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Gate (front finalPart sign penalty)

variable {A B X g : Nat} {d : Bool} {u v : List Event}

theorem delayed (A : Nat) (d : Bool) (c : X≤B) (e : g=size B (u++.check::v)) :
    cutoff A B (u++.check::v)+3060≤
      date A B g X d u+time (!sign (level d X u)) (after g X d u v) ∧
    value (!sign (level d X u)) (after g X d u v)=true := by
  let z := level d X u
  obtain ⟨h,l⟩ := valid d c e
  obtain ⟨k,f⟩ := Gate.exchanged (state d (jobs u)) g z h l
  have margin := Gate.margin g z l
  obtain ⟨_,_,_,t,_⟩ := Wander.algebra d (compile g u) (front g z)
  obtain ⟨_,_,b,s,_⟩ := Wander.algebra (!sign z) (finalPart g z) (compile g v++ending g)
  obtain ⟨_,_,n,y,_⟩ := Wander.algebra false (compile g v) (ending g)
  obtain ⟨_,p,q⟩ := steps g u d
  obtain ⟨_,r,m⟩ := steps g v false
  obtain ⟨_,w,j⟩ := end_cost g (state false (jobs v))
  have y1 := bound d (jobs u)
  have y2 := bound false (jobs v)
  rw [length_jobs] at y1 y2
  rw [cutoff,aim,←e,(gate_split g u v).2.2,date,before,after,t,q,b,s,f,y,n,m,w,j,base]
  simp only [size,List.length_append,List.length_cons] at e
  exact ⟨by omega,rfl⟩

theorem later (A : Nat) (d : Bool) (c : X≤B) (e : g=size B (u++.check::v))
    (p : 0<level d X (u++.check::v)) :
    date A B g X d u≤alarmAt A B (u++.check::v) (level d X (u++.check::v)) := by
  obtain ⟨a,_,_⟩ := reach_cost A B X _ c d p
  obtain ⟨h,l⟩ := valid d c e
  rw [←a,reach,←e,(gate_split g u v).1,Gate.divide g _ h l]
  simp only [List.append_assoc]
  rw [←List.append_assoc (compile g u),date,before,(Wander.algebra d (compile g u++front g (level d X u)) _).2.2.2.1]
  omega

theorem transfer (d : Bool) (g : Nat) (z : Int) (h : - (↑g:Int)≤z) (l : z≤↑g) :
    time d (front g z)+time (sign z) (finalPart g z)=Gate.ticks g ∧
    value (sign z) (finalPart g z)=true := by
  have a := (Gate.costs d g).2
  rw [Gate.divide g _ h l,(Wander.algebra _ _ _).2.2.2.1,
    (Wander.algebra _ _ _).2.2.1,(Gate.locate d g _ l).2] at a
  exact a

theorem branch (g : Nat) (z : Int) (h : - (↑g:Int)≤z) (l : z≤↑g) (b : Bool) :
    time b (finalPart g z)=time (sign z) (finalPart g z)+
      (if b=sign z then 0 else penalty g z) ∧
    value b (finalPart g z)=decide (b=sign z) := by
  obtain ⟨a,c⟩ := transfer true g z h l
  obtain ⟨y,r⟩ := Gate.exchanged true g z h l
  by_cases e : b=sign z
  · rw [if_pos e,decide_eq_true e,e,Nat.add_zero,c]
    exact ⟨rfl,rfl⟩
  rw [if_neg e,decide_eq_false e,show b=(!sign z) by cases b <;> cases f : sign z <;> simp_all,r]
  exact ⟨by omega,rfl⟩

end Rule30.LampStop.Octave.Meter.Stream
