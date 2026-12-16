import Rule30.TrackQuorumStation
import Rule30.Center

/-! An arbitrary stationary two-sample detector must select a
single pair if the two sites have distinct causal rays. For adjacent
space or time samples we can also exclude some singleton alarms. -/
namespace Rule30.TrackQuorum
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem edge (p : CTS.Program) (w : Word) :
    Center.Edge ((Queue.code p).row w) (Queue.start p w) := by
  refine ⟨TrackLyric.Rays.edge p w,fun i l => ?_⟩
  rw [Queue.encoded,Queue.outside _ _ _ (.inl l)]

theorem falls {x : Row} {a : Int} (h : Center.Edge x a) (s : Int) (cut : Nat) :
    ∃t,cut≤t ∧ run x t s=true ∧ run x (t+1) s=false := by
  obtain ⟨u,l,r⟩ := Center.later_high h s cut
  apply Classical.byContradiction
  intro e
  have high (n : Nat) : run x (u+n) s=true := by
    induction n with
    | zero => exact r
    | succ n ih =>
      rw [←Nat.add_assoc]
      cases w : run x (u+n+1) s
      · exact False.elim (e ⟨_,by omega,ih,w⟩)
      rfl
  have all (t : Nat) (k : u≤t) : run x t s=true := by
    simpa only [Nat.add_sub_of_le k] using high (t-u)
  obtain ⟨t,b,c⟩ := Center.later_high h (s-1) u
  have d := all (t+1) (by omega)
  rw [run,step,localRule,c,all t b,Bool.true_or] at d
  contradiction

theorem rises {x : Row} {a : Int} (h : Center.Edge x a) (s : Int) (cut : Nat) :
    ∃t,cut≤t ∧ run x t s=false ∧ run x (t+1) s=true := by
  obtain ⟨u,l,_,r⟩ := falls h s cut
  apply Classical.byContradiction
  intro e
  have low (n : Nat) : run x (u+1+n) s=false := by
    induction n with
    | zero => exact r
    | succ n ih =>
      rw [←Nat.add_assoc]
      cases w : run x (u+1+n+1) s
      · rfl
      exact False.elim (e ⟨_,by omega,ih,w⟩)
  obtain ⟨t,b,c⟩ := Center.later_high h s (u+1)
  have d := low (t-(u+1))
  rw [Nat.add_sub_of_le b,c] at d
  contradiction

theorem highPair {x : Row} {a : Int} (h : Center.Edge x a) (s : Int) (cut : Nat) :
    ∃t,cut≤t ∧ run x t s=true ∧ run x t (s+1)=true := by
  obtain ⟨t,l,r,e⟩ := falls h (s+1) cut
  rw [run,step,localRule,Int.add_sub_cancel,r,Bool.true_or] at e
  exact ⟨t,l,by simpa using e,r⟩

structure Point where
  time : Nat
  site : Int

def Point.ray (u : Point) := u.site-u.time
def Point.read (u : Point) (x : Row) (t : Nat) := run x (t+u.time) u.site
abbrev PairTest := Bool → Bool → Bool
def pair (u v : Point) (F : PairTest) : Alarm := fun x t => F (u.read x t) (v.read x t)=true
def Single (F : PairTest) (a b : Bool) := ∀x y,F x y=true ↔ x=a ∧ y=b
def Unique (F : PairTest) := ∀a b c d,F a b=true → F c d=true → a=c ∧ b=d

theorem Point.both {x : Row} {a : Int} (h : Center.Edge x a) (u : Point) (cut : Nat)
    (b : Bool) : ∃t,cut≤t ∧ u.read x t=b := by
  obtain ⟨t,l,c,d⟩ := falls h u.site (cut+u.time)
  cases b
  · exact ⟨t+1-u.time,by omega,by rw [read,Nat.sub_add_cancel (by omega),d]⟩
  exact ⟨t-u.time,by omega,by rw [read,Nat.sub_add_cancel (by omega),c]⟩

variable {u v : Point} {F : PairTest} {cut h : Nat}

theorem Point.split {x y : Row} {j : Int} {t : Nat} (r : Rightmost x y j) (e : u.ray=j+t)
    (l : u.ray<v.ray) : u.read x t≠u.read y t ∧ v.read x t=v.read y t := by
  unfold Point.ray at e l
  have a := (Ruler.front r (t+u.time)).1
  rw [Ruler.frame,Ruler.frame,show j+↑(t+u.time:Nat)=u.site by omega] at a
  refine ⟨a,?_⟩
  apply light_cone
  intro k b _
  exact r.2 _ (by omega)

theorem pair_covers (p : CTS.Program) (l : u.ray<v.ray)
    (b : (cut:Int)≤u.ray+4+24*(h:Int)) (g : ∀c,F false c=true ∨ F true c=true) :
    Covers p (pair u v F) cut h := by
  intro n d k e f x y r
  obtain ⟨t,a,z⟩ := station p u.ray cut h b n d k e f
  obtain ⟨c,w⟩ := Point.split r z l
  have hit : pair u v F x t ∨ pair u v F y t := by
    rw [pair,pair,w]
    cases i : u.read x t <;> cases j : u.read y t <;> rw [i,j] at c
    · contradiction
    · exact g _
    · exact Or.symm (g _)
    contradiction
  exact hit.imp (fun q => ⟨t,a,q⟩) (fun q => ⟨t,a,q⟩)

theorem pair_many (l : u.ray<v.ray) (b : ¬Unique F) (cut : Nat) :
    ∃N : Nat,∀n,N≤n → Heard (pair u v F) cut (infinite n) := by
  by_cases g : ∀c,F false c=true ∨ F true c=true
  · obtain ⟨N,q⟩ := (pair_covers Track.Fixed.source l (h:=(↑cut-u.ray).toNat)
      (cut:=cut) (by omega) g).falseAlarms
    exact ⟨N,fun n h => (q n h).2⟩
  have singleColumn : ∃c,∀a,F a c=true := by
    apply Classical.byContradiction
    intro e
    apply b
    intro i j k m a z
    have same : j=m := by
      apply Classical.byContradiction
      intro h
      apply g
      intro c
      rcases (show ∀a b c : Bool,a≠b → c=a ∨ c=b by decide) _ _ c h with rfl | rfl
      · cases i <;> first | exact Or.inl a | exact Or.inr a
      cases k <;> first | exact Or.inl z | exact Or.inr z
    subst m
    refine ⟨?_,rfl⟩
    apply Classical.byContradiction
    intro h
    apply e
    refine ⟨j,fun c => ?_⟩
    rcases (show ∀a b c : Bool,a≠b → c=a ∨ c=b by decide) _ _ c h with rfl | rfl
    · exact a
    exact z
  obtain ⟨c,t⟩ := singleColumn
  refine ⟨0,fun n _ => ?_⟩
  obtain ⟨i,j,k⟩ := Point.both (edge Track.Fixed.source (Track.Fixed.input loop ⟨0,n,0⟩)) v cut c
  exact ⟨i,j,by change F _ (v.read (infinite n) i)=true;change v.read (infinite n) i=c at k;rw [k];exact t _⟩

theorem pair_false (l : u.ray≠v.ray) (b : ¬Unique F) (cut : Nat) :
    ∃N : Nat,∀n,N≤n → ¬Track.Fixed.report (infinite n) ∧ Heard (pair u v F) cut (infinite n) := by
  by_cases e : u.ray<v.ray
  · obtain ⟨N,q⟩ := pair_many e b cut
    exact ⟨N,fun n h => ⟨never n,q n h⟩⟩
  let G : PairTest := fun a c => F c a
  have d : ¬Unique G := fun y => b (fun a c h k s t =>
    ⟨(y c a k h s t).2,(y c a k h s t).1⟩)
  obtain ⟨N,q⟩ := pair_many (by omega : v.ray<u.ray) d cut
  exact ⟨N,fun n h => ⟨never n,q n h⟩⟩

end Rule30.TrackQuorum
