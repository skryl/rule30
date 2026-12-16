import Rule30.DoubleRelayBobbinTrackLatch

/-! A singleton can appear only after a real halting command. No
intermediate sweep of a live command admits a singleton. Conversely
a sufficiently long all-zero command suffix reaches the fixed orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type}

structure Simulation (c : Controller α) (P : Word) (R : List α → Word → Prop) : Prop where
  active : ∀w t,R w t → w≠[]
  step : ∀w t,Ready c w → R w t → ∃h,t.length%2^(h+2)=2^h ∧ 2*2^(h+2)≤t.length ∧
    if kind c w=.halt then ∃n,Select (P++[false]) t h=Z n
    else R (Track.step c w) ([false] ++ Select (P++[false]) t h)

namespace Simulation
variable {c : Controller α} {P : Word} {R : List α → Word → Prop}
    {w : List α} {t : Word}

theorem sound (p : Simulation c P R)
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : R w t) (i : Nat) (d : ((machine P).state (false,t) i).2.length=1) :
    Halts (Track.step c) (·=[]) w := by
  induction i using Nat.strongRecOn generalizing w t with
  | ind i ih =>
    obtain ⟨h,l,b,g⟩ := p.step w t (safe 0 (p.active w t rel)) rel
    by_cases z : kind c w=.halt
    · exact ⟨1,by rw [iterateSource,iterateSource,Track.step,z]⟩
    rw [if_neg z] at g
    have y : h+2≤i := by
      apply Nat.le_of_not_gt
      intro q
      have := prior P t h l b i q
      omega
    obtain ⟨j,e⟩ := ih (i-(h+2)) (by omega) (fun n => safe (n+1)) g
      (by rw [←selected P t h l,←Machine.advance,Nat.add_sub_of_le y];exact d)
    exact ⟨j+1,e⟩

theorem complete (p : Simulation c P R)
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : R w t) (q : Halts (Track.step c) (·=[]) w) :
    ∃k,∀i,(machine P).state (false,t) (k+2*i)=(false,[false]) := by
  obtain ⟨j,e⟩ := q
  induction j generalizing w t with
  | zero => exact False.elim ((p.active w t rel) e)
  | succ j ih =>
    obtain ⟨h,l,_,g⟩ := p.step w t (safe 0 (p.active w t rel)) rel
    by_cases z : kind c w=.halt
    · rw [if_pos z] at g
      obtain ⟨n,y⟩ := g
      obtain ⟨k,f⟩ := allzero P n
      exact ⟨h+2+k,fun i => by rw [Nat.add_assoc,Machine.advance,selected P t h l,y];exact f i⟩
    rw [if_neg z] at g
    obtain ⟨k,f⟩ := ih (fun n => safe (n+1)) g e
    exact ⟨h+2+k,fun i => by rw [Nat.add_assoc,Machine.advance,selected P t h l];exact f i⟩

end Simulation
end Rule30.DoubleRelay.Bobbin.Track.Latch
