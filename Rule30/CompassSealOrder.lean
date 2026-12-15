import Rule30.CompassSealAlarm

/-!
The valid rows occur exactly in source order. Consecutive
nonempty source steps give consecutive valid rows. This concerns
the history-bearing indices on the original unedited orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Bell (emit)

variable {p : Target} {u v w x y : Word} {j t : Nat} {b : Bool}

theorem split (g : check p j w (u++x) y=true) :
    ∃ z, check p j w u z=true ∧ check p (j+u.length) z x y=true := by
  induction u generalizing j w with
  | nil => exact ⟨w,empty.mpr rfl,g⟩
  | cons a u ih =>
    rw [List.cons_append] at g
    obtain ⟨z,rfl,f⟩ := peel.mp g
    obtain ⟨r,k,q⟩ := ih f
    exact ⟨r,peel.mpr ⟨z,rfl,k⟩,by
      rw [List.length_cons,show j+(u.length+1)=j+1+u.length by omega];exact q⟩

theorem lt (h : check p 0 w u v=true) (g : check p 0 w x y=true)
    (l : u.length<x.length) : date p w u v<date p w x y := by
  obtain ⟨s,k,eq,sz⟩ : ∃ s k : Word, x=s++k ∧ s.length=u.length :=
    ⟨x.take u.length,x.drop u.length,(List.take_append_drop ..).symm,by
      rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt l)]⟩
  subst x
  obtain ⟨z,d,e⟩ := split g
  obtain ⟨rfl,rfl⟩ := unique h d sz.symm
  cases k with
  | nil => simp at l
  | cons c k =>
    rw [Nat.zero_add] at e
    obtain ⟨a,rfl,f⟩ := peel.mp e
    have m : check p (u++[c]).length (a++emit p u.length c) k y=true := by
      simpa using f
    have q := increasing (u++[c]) m
    rw [List.append_assoc,List.singleton_append] at q
    have r := later p u c a
    have o := reachable h
    unfold date;omega

theorem order (h : check p 0 w u v=true) (g : check p 0 w x y=true) :
    date p w u v<date p w x y ↔ u.length<x.length := by
  refine ⟨?_,lt h g⟩
  intro e
  rcases Nat.lt_trichotomy u.length x.length with z|z|z
  · exact z
  · obtain ⟨rfl,rfl⟩ := unique h g z
    omega
  have := lt g h z
  omega

theorem adjacent (h : check p 0 w u (b::v)=true) :
    let t := date p w u (b::v)
    let r := date p w (u++[b]) (v++emit p u.length b)
    Entry (run (Bell.input p w) t) ∧ Entry (run (Bell.input p w) r) ∧ t<r ∧
      ∀ n, t<n → n<r → ¬Entry (run (Bell.input p w) n) := by
  have z := extend h
  rw [Nat.zero_add] at z
  refine ⟨(when ..).mpr ⟨u,_,h,rfl⟩,(when ..).mpr ⟨_,_,z,rfl⟩,forward h,?_⟩
  intro n a b1 g
  obtain ⟨x,y,d,rfl⟩ := (when ..).mp g
  have q := (order h d).mp a
  have v := (order d z).mp b1
  rw [List.length_append,List.length_singleton] at v
  omega

theorem earliest (h : check p 0 w u v=true)
    (m : p.marked (state p u.length v))
    (b : ∀ i<u.length, ¬p.marked (iterateSource CTS.next (CTS.initial p.prog w) i)) :
    Alarm (run (Bell.input p w) (date p w u v)) ∧
      ∀ t<date p w u v, ¬Alarm (run (Bell.input p w) t) := by
  refine ⟨(tick ..).mpr ⟨_,_,h,rfl,m⟩,?_⟩
  intro t lt a
  obtain ⟨x,y,g,rfl,f⟩ := (tick ..).mp a
  apply b x.length ((order g h).mp lt)
  rw [begin,legal g,Nat.zero_add];exact f

end Rule30.Rotor.Front.Pair.Compass.Seal
