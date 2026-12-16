import Rule30.ForwardLoomCycleOutput

/-! A report gives the first spatial 01, the adjacent 11 packet,
the first missing beat and the first unclocked double low. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched Watched.Control

structure Strike (X : Row) (j : Nat) : Prop where
  packet : Sent X (2*j)
  missed : Missing X j

structure Safe (X : Row) : Prop where
  silent : ¬alarm.eventually X
  high : ∀j,beat X j=true

variable {X Y : Row} {n j : Nat}

theorem Strike.first (h : Strike X j) : firstGap X (2*j) := by
  refine ⟨⟨((alarm_iff _).mp h.packet.1.1).1,h.missed.1⟩,fun s l e => ?_⟩
  exact Bool.false_ne_true ((adjacent e).symm.trans (h.missed.2 _ (by omega)))

theorem Safe.intact (h : Safe X) : ¬doubleLow X := by
  rintro ⟨t,e⟩
  exact Bool.false_ne_true ((adjacent e).symm.trans (h.high _))

theorem Route.strike (g : Route X n Y) (h : Strike Y j) : Strike X (n+j) :=
  ⟨by rw [Nat.mul_add];exact Sent.prepend g.clear h.packet,g.beats.broken h.missed⟩

theorem Route.safe (g : Route X n Y) (h : Cycle.Safe Y) : Cycle.Safe X :=
  ⟨mt g.clear.eventual.mp h.silent,g.beats.stays h.high⟩

theorem pulse (g : east X=[true,false,true,true]) (h : X 0=false) (a : X (-1)=true) :
    Strike X 0 := by
  simp only [east,List.cons.injEq,and_true] at g
  refine ⟨⟨⟨(alarm_iff _).mpr ⟨h,g.1⟩,fun i l => by omega⟩,?_⟩,?_,fun i l => by omega⟩
  · change [X 3,X 4]=[true,true]
    rw [g.2.2.1,g.2.2.2]
  change localRule (X (-1)) (X 0) (X 1)=false
  rw [a,h,g.1]
  rfl

theorem trip {x : Nat} (h : low (latched false) x) (u : Rail) (o : Bool) :
    Strike (Recall.line (tail o true) u x) 2 := by
  obtain ⟨e,g,f,a⟩ := space o h u
  exact e.strike (pulse g f a)

theorem loud {o : Bool} {x : Nat} (h : low (home (false ^^ o)) x) (u : Rail) :
    Strike (Recall.line (Cycle.frame o true) u x) 11 := by
  obtain ⟨y,k,e⟩ := gate h true u
  exact e.strike (trip k u o)

theorem resting (x : Nat) : Cycle.Safe (build Probe.settle x) := by
  have g (i : Nat) : run (build Probe.settle x) i 0=true := Probe.stays x i 0 (by decide)
  refine ⟨?_,fun j => g _⟩
  rintro ⟨i,f⟩
  exact Bool.false_ne_true (((alarm_iff _).mp f).1.symm.trans (g i))

end Rule30.ForwardLoom.Cycle
