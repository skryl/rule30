import Rule30.TrackSpoolFiveTable
import Rule30.TrackSpoolSecondRail

/-! Every input on the separator-free board reaches its exact
five-state panels at the same scheduled 24-step offset. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross fill)
set_option Elab.async false
set_option maxHeartbeats 1800000

def Live (x : Row) (s : Nat) (z : Int) (u : Count) (r : Nat) (bs : Word) :=
  Cross.border x s z 24=entry u ∧
    Cross.view x (s+24) z (Second.ribbon r bs).length=Second.ribbon r bs

variable {x : Row} {s e i j n r : Nat} {z : Int} {u : Count} {b : Bool} {bs : Word}

theorem display (u : Count) (r : Nat) :
    (fill (panel u) r).length=Second.width r := by rw [Cross.size,length];rfl

theorem repeated (u : Count) (r : Nat) :
    cross (entry u) (fill Second.stock r)=(entry u,fill (panel u) r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [fill,Cross.join,hold];dsimp only;rw [ih];rfl

theorem transfer (u : Count) (r : Nat) (b : Bool) :
    cross (entry u) (Second.lane r b)=(entry (u.move b),
      fill (panel u) r ++ (burst u b ++ fill (panel (u.move b)) r)) := by
  rw [Second.lane,Cross.join,repeated]
  dsimp only
  rw [Cross.join,process,repeated]

theorem live (h : Front.East x z) (f : Second.Fits x z r bs)
    (l : Second.span r*bs.length≤e) : Live x (Second.time e) z .zero r bs := by
  refine ⟨Second.lead h _,?_⟩
  rw [Second.future,←Cross.later,Cross.recalled h (by rwa [Second.measure])]
  exact f

theorem ordinary (a : Second.span r*bs.length≤e) (z : Int) :
    Live (Second.load z r bs) (Second.time e) (Second.top z r) .zero r bs :=
  live (Second.east _ _ _) (Second.fits _ _ _) a

theorem pass (h : Live x s z u r (b::bs)) :
    Live x s (Second.lower z r) (u.move b) r bs ∧
    Cross.view x s z (Second.span r)=fill (panel u) r ++
      (burst u b ++ fill (panel (u.move b)) r) := by
  obtain ⟨a,t⟩ := Second.split _ h.2
  have g := Cross.block x s z 24 (Second.span r)
  rw [a,h.1,transfer] at g
  exact ⟨⟨(congrArg Prod.fst g).symm,t⟩,(congrArg Prod.snd g).symm⟩

theorem parts (h : Live x s z u r (b::bs)) :
    Cross.view x s z (Second.width r)=fill (panel u) r ∧
    Cross.view x s (Second.origin z r) 100=burst u b ∧
    Cross.view x s (Second.post z r) (Second.width r)=fill (panel (u.move b)) r := by
  have g := (pass h).2
  rw [show Second.span r=Second.width r+(100+Second.width r) by
    unfold Second.span Second.width;omega,Cross.collect] at g
  have t := List.append_inj g (by rw [Cross.length,display])
  have f := t.2
  rw [Cross.collect] at f
  exact ⟨t.1,List.append_inj f (by rw [Cross.length,burst,Cross.width];rfl)⟩

theorem stripe (h : Cross.view x s z (Second.width r)=fill (panel u) r)
    (l : i<r) (q : j<20) :
    (panel u)[j]?=some (Cross.raw x s (z-↑(20*i+j:Nat))) := by
  have t := Cross.look x s z (Second.width r) (20*i+j) (by unfold Second.width;omega)
  rw [h] at t
  have k (m a : Nat) (b : a<m) : (fill (panel u) m)[20*a+j]?=(panel u)[j]? := by
    induction m generalizing a with
    | zero => omega
    | succ m ih =>
      rw [fill]
      cases a with
      | zero => rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [length];omega)]
      | succ a =>
        rw [List.getElem?_append_right (by rw [length];omega),length,
          show 20*(a+1)+j-20=20*a+j by omega,ih _ (by omega)]
  rwa [k r i l] at t

theorem lastPanel (h : Live x s z (Count.label n) r bs) (ne : bs≠[]) :
    Cross.view x s (Second.post (Second.tail z r bs.length) r) (Second.width r)=
      fill (panel (Count.label (n+bs.count false))) r := by
  induction bs generalizing z n with
  | nil => contradiction
  | cons b bs ih =>
    have p : n+(b::bs).count false=n+(if b then 0 else 1)+bs.count false := by
      cases b <;> simp <;> omega
    rw [p]
    by_cases l : bs=[]
    · subst bs
      rw [Second.tail,List.length_cons,List.length_nil,Nat.sub_self,Nat.mul_zero,
        Int.natCast_zero,Int.sub_zero,List.count_nil,Nat.add_zero,←Count.step]
      exact (parts h).2.2
    have f : Second.tail z r (b::bs).length=Second.tail (Second.lower z r) r bs.length := by
      have a := List.length_pos_iff.mpr l
      rw [Second.tail,Second.tail,List.length_cons,Nat.add_sub_cancel,
        show Second.span r*bs.length=Second.span r*(bs.length-1)+Second.span r by
          conv => lhs;rw [show bs.length=bs.length-1+1 by omega]
          rw [Nat.mul_succ]]
      unfold Second.lower
      omega
    have m := (pass h).1
    rw [Count.step] at m
    rw [f]
    exact ih m l

theorem endAt (z : Int) (a : Second.span r*bs.length≤e) (ne : bs≠[]) :
    Cross.view (Second.load z r bs) (Second.time e)
      (Second.post (Second.tail (Second.top z r) r bs.length) r) (Second.width r)=
        fill (panel (Count.label (bs.count false))) r := by
  have g := lastPanel (n:=0) (ordinary a z) ne
  rwa [Nat.zero_add] at g

end Rule30.TrackSpool.Five
