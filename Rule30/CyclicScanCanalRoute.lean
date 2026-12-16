import Rule30.CyclicScanCanalGroup

/-! A delayed one-bit input can start an active-low Coupler
and drive the stationary Meter from tick zero. Nothing in the prefix
through the receiver needs to be specified before contact. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open Meter (Trigger Clear)

def base (n : Nat) : Int := 41*↑n
def contact (n : Nat) := base n+31
def length (s r : Nat) := s%34 + 8*(s/34) + 8 + 26*r
def arrival (s n : Nat) := s + (72+129*(n-1))
def laps (s n : Nat) := (arrival s n+117)/26

structure Room (s n : Nat) : Prop where
  bound : ∀ k≤s, k%17+4*(k/17)<n
  phase : n%26=(s+8)%26

variable {s n t : Nat} {x : Row} {y : Nat → Row}

theorem sized (h : s%17=9) (r : Nat) : Room s (length s r) := by
  constructor
  · intro k l;unfold length;omega
  unfold length;omega

theorem Room.positive (h : Room s n) : 0<n := by have := h.bound 0 (by omega);omega

theorem Room.lap (h : Room s n) : arrival s n+117=26*laps s n := by
  have := h.positive
  have := h.phase
  unfold laps arrival;omega

theorem Room.line (h : Room s n) (q : Lower x (base n) 4) :
    Lower x 41 (11+s) := by
  have := h.positive
  have := h.phase
  have f := Coupler.downstream q (n-1)
  rw [show base n-41*↑(n-1:Nat)=41 by unfold base;omega] at f
  exact f.phase (by omega)

theorem Room.protected (h : Room s n) (q : Lower (run x s) (base n) 4) (l : t≤s) :
    Lower (run x t) 41 (11+t) := by
  rw [←Nat.add_sub_of_le l,run_add] at q
  have f := rewind _ q
  let j := (s-t)%17+4*((s-t)/17)
  have a : j<n := h.bound (s-t) (by omega)
  have v := Coupler.downstream f (n-j-1)
  rw [show base n-41*↑((s-t)%17+4*((s-t)/17):Nat)-41*↑(n-j-1:Nat)=41 by
    unfold base j at *;omega] at v
  have := h.phase
  exact v.phase (by unfold j;omega)

structure Linked (y : Nat → Row) (s n : Nat) : Prop where
  room : Room s n
  prior : ∀ t<s, Lower (y t) 41 (11+t)
  panel : Coupler.Panel (y s) (base n)
  future : ∀ i, y (s+i)=run (y s) i

theorem linked (h : Room s n) (q : Coupler.Panel (run x s) (base n)) :
    Linked (run x) s n := ⟨h,fun _ l => h.protected q.1 (by omega),q,fun _ => run_add _ _ _⟩

theorem Linked.negative (h : Linked y s n) (g : y s (contact n)=true) : Clear y := by
  intro t
  by_cases l : t<s
  · exact h.prior _ l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have a := (h.panel.block g).1 (n-1)
  have := h.room.positive
  rw [show base n-41*↑(n-1:Nat)=41 by unfold base;omega] at a
  rw [h.future,←Nat.add_assoc]
  exact Coupler.rhythm (h.room.line h.panel.1) _ (fun _ _ => a _)

theorem Linked.positive (h : Linked y s n) (g : y s (contact n)=false) :
    Trigger y (laps s n) := by
  have a := h.panel.send g (n-1)
  have := h.room.positive
  rw [show base n-41*↑(n-1:Nat)=41 by unfold base;omega] at a
  apply Meter.triggered (m:=arrival s n) _ _ _ h.room.lap
  · intro t l
    by_cases e : t<s
    · exact h.prior _ e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [h.future,←Nat.add_assoc]
    exact Coupler.rhythm (h.room.line h.panel.1) _
      (fun i hi => a.1.2 i (by unfold arrival at l;omega))
  · rw [arrival,h.future];exact a.2
  intro i
  rw [arrival,Nat.add_assoc s,h.future,h.future,run_add]

end Rule30.CyclicScan.Canal
