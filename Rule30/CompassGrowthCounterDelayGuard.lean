import Rule30.CompassGrowthCounterDelayAddress

/-!
A single discrepancy below the current address preserves the entire
instruction. It affects the observation clock exactly when it enters
the suffix checked for the next instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
open Ruler (frame front)
open Scale.Fresh (Ready)

structure Shadow (u v : Window) (j : Int) : Prop where
  ready : Ready v.data (-↑v.width)
  width : v.width=u.width
  diff : Rightmost v.data u.data j

def flip (u : Window) (j : Int) : Window :=
  ⟨replace u.data j (!u.data j),u.width⟩

variable {k : Nat} {p : Program k} {c : State k} {u v : Window} {j : Int}

theorem changed (h : Regular p c u) (l : -(u.width:Int)<j) (r : j<0) :
    Shadow u (flip u j) j := by
  obtain ⟨_,g⟩ := h.holds
  have a := g.ready.replace_at l r (!u.data j)
  have e : (flip u j).width=u.width := measured a (Nat.le_refl _)
  refine ⟨by rw [e];exact a,e,?_,?_⟩
  · simp [flip,replace]
  intro i hi
  simp [flip,replace,show i≠j by omega]

theorem Shadow.same (a : Shadow u v j) (h : Regular p c u) (l : j<ray k u) :
    Holds p c v := by
  apply copy h.holds a.ready a.width
  intro i b
  exact a.diff.2 i (Int.lt_of_lt_of_le l b)

theorem Shadow.equal (a : Shadow u v j) (h : Regular p c u) (l : j<ray k u) :
    (post v).width=(post u).width ∧
      bit p (post v)=bit p (post u) ∧
      relay p (post v)=relay p (post u) ∧
      Fast.cut p (post v)=Fast.cut p (post u) := by
  have d := a.same h l
  have e := d.recovered (signal p v)
  rw [unchanged] at e
  have y : (post v).width=(post u).width := by rw [e.1,a.width,h.posted.2.1]
  have f := d.step.2.2.2.1.trans h.posted.2.2.2.symm
  exact ⟨y,d.step.2.1.trans h.holds.step.2.1.symm,f,by rw [Fast.cut,y,f,Fast.cut]⟩

theorem Shadow.guard (a : Shadow u v j) (h : Regular p c u) (l : j<ray k u) :
    accepts p (post v)=true ↔ j<ray k (follow p u) := by
  obtain ⟨e,_,_,f⟩ := a.equal h l
  have d : Rightmost (post v).data (post u).data j := front a.diff 1
  have g : j<0 := by
    obtain ⟨i,q⟩ := h.holds
    have b := q.marker.order
    have z := q.negative
    unfold ray at l
    omega
  obtain ⟨y,o⟩ := h.posted.1
  rw [accepts,decide_eq_true_iff,e,f,h.cut.1,←o]
  constructor
  · rintro ⟨_,r⟩
    apply Classical.byContradiction
    intro b
    have z := r ⟨(-j).toNat,by omega⟩
    dsimp only at z
    rw [show -↑(-j).toNat=j by omega] at z
    exact d.1 z
  intro b
  refine ⟨y,?_⟩
  intro i
  have := i.isLt
  exact d.2 _ (by omega)

theorem Shadow.next (a : Shadow u v j) (h : Regular p c u)
    (l : j<ray k (follow p u)) :
    cost p v=cost p u ∧ Shadow (follow p u) (follow p v) j := by
  have f := Int.lt_trans l h.cut.2
  have d := (a.guard h f).mpr l
  obtain ⟨e,_,r,_⟩ := a.equal h f
  have x : cost p v=cost p u := by
    rw [cost,jump,if_pos d,e,r,cost,jump,if_pos h.posted.2.2.1]
  have b : Holds p (Two.step p c) (follow p v) := (advance (a.same h f)).2
  obtain ⟨_,u0⟩ := h.holds
  obtain ⟨_,z⟩ := b
  have t := z.ready
  have w : (follow p v).width=(follow p u).width := by
    have width {q : Window} (s : Ready q.data (-↑q.width)) :
        (follow p q).width=q.width+2*cost p q := by
      have g := s.after (cost p q)
      rw [←follows,show -(q.width:Int)-2*↑(cost p q)= -↑(q.width+2*cost p q:Nat)
        by omega] at g
      have m : (follow p q).bound=(post q).width+2*jump p (post q) := rfl
      have y : (post q).width=q.width+2 := by
        have o := s.after 1
        rw [show -(q.width:Int)-2*↑(1:Nat)= -↑(q.width+2:Nat) by omega] at o
        exact measured o (Nat.le_refl _)
      exact measured g (by rw [m,y,cost];omega)
    rw [width a.ready,width u0.ready,a.width,x]
  refine ⟨x,t,w,?_⟩
  rw [follows,follows,x]
  exact front a.diff _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
