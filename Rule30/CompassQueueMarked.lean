import Rule30.CompassQueueMark

/-!
Every occurrence of the designated source instruction corresponds to
a finite positive trial at that particular source step and conversely.
The actual observer quantifies the step only up to the proposed time.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Plan (Target)
open CTS (Config initial next)
open Ruler (frame)

def atStep (size d mark : Nat) : Nat → Row → Nat → Bool
  | 0, x, t => someUpTo t fun a =>
      decide (0<a ∧ budget d a=t) && markedAt size d mark x a
  | m+1, x, t => someUpTo t fun a =>
      decide (0<a ∧ budget d a≤t) && eventAt size d x false a &&
        atStep size d mark m (frame x (budget d a)) (t-budget d a)

def announce (size d mark : Nat) (x : Row) (t : Nat) :=
  someUpTo t fun m => atStep size d mark m x t

theorem markSound {p : Target} {c : Config p.prog} {x : Row} {m t : Nat}
    (h : State c x) (f : atStep p.prog.size (data p.prog).length p.mark.val m x t=true) :
    p.marked (iterateSource next c m) ∧ m<t := by
  induction m generalizing c x t with
  | zero =>
    simp only [atStep,anyBound,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨a,u,⟨v,_⟩,g⟩ := f
    exact ⟨(readMark h).mpr ⟨a,v,g⟩,by omega⟩
  | succ m ih =>
    simp only [atStep,anyBound,Bool.and_eq_true,decide_eq_true_eq,checked h,
      budget,←clockTicks _ x] at f
    obtain ⟨a,_,⟨⟨u,v⟩,g⟩,z⟩ := f
    have := minimum (data p.prog).length x a
    obtain ⟨r,s⟩ := ih (guarded h g).2 z
    exact ⟨r,by omega⟩

theorem markComplete {p : Target} {c : Config p.prog} {x : Row} {m : Nat}
    (h : State c x) (f : p.marked (iterateSource next c m)) :
    ∃ t, atStep p.prog.size (data p.prog).length p.mark.val m x t=true := by
  induction m generalizing c x with
  | zero =>
    obtain ⟨a,u,v⟩ := (readMark h).mp f
    refine ⟨ticks (data p.prog).length x a,?_⟩
    simp only [atStep,anyBound,Bool.and_eq_true,decide_eq_true_eq,budget,←clockTicks _ x]
    exact ⟨a,minimum ..,⟨u,rfl⟩,v⟩
  | succ m ih =>
    obtain ⟨b,a,u,g,d,r⟩ := command h
    have e : b=false := by
      cases b
      · rfl
      exact False.elim (silent (d.mp rfl) _ f)
    obtain ⟨t,z⟩ := ih (r e) f
    refine ⟨ticks (data p.prog).length x a+t,?_⟩
    simp only [atStep,anyBound,Bool.and_eq_true,decide_eq_true_eq,checked h,
      budget,←clockTicks _ x]
    have := minimum (data p.prog).length x a
    refine ⟨a,by omega,⟨⟨u,by omega⟩,(g ..).mpr ⟨e.symm,rfl⟩⟩,?_⟩
    rwa [Nat.add_sub_cancel_left]

theorem markedStep {p : Target} {c : Config p.prog} {x : Row} (h : State c x) (m : Nat) :
    p.marked (iterateSource next c m) ↔
      ∃ t, atStep p.prog.size (data p.prog).length p.mark.val m x t=true := by
  refine ⟨markComplete h,?_⟩
  rintro ⟨t,a⟩
  exact (markSound h a).1

theorem marked (p : Target) (w : Pulse.Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, announce p.prog.size (data p.prog).length p.mark.val ((code p.prog).row w) t=true := by
  have h := ready p.prog w
  simp only [announce,anyBound]
  constructor
  · rintro ⟨m,g⟩
    obtain ⟨t,z⟩ := markComplete h g
    exact ⟨t,m,Nat.le_of_lt (markSound h z).2,z⟩
  rintro ⟨_,m,_,a⟩
  exact ⟨m,(markSound h a).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue
