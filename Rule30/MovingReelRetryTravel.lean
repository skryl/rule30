import Rule30.MovingReelRetryPast

/-! All ordinary detector times from initialization, with the same
station for arbitrary travel lengths. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan
open ForwardLoom.Braid (view)
open Packet (Has)

variable {x : Row} {a m t : Nat} {v : Bool}

theorem Journey.sent (h : Journey x a m v) (e : m%2=0) :
    Sender (run x (lead a m)) (initial v) := by
  rw [lead,run_add]
  simpa [e] using h.start.arrive

theorem Journey.operates (h : Journey x a m v) (e : m%2=0) :
    Operating x (lead a m+17) (initial v) := by
  rw [Operating,run_add];exact (h.sent e).consume

theorem Journey.report (h : Journey x a m v) (e : m%2=0) (g : watch x t) :
    accepted (lead a m+17) (initial v) t := by
  have b := h.operates e
  let u := lead a m+17
  have z := h.exclude g
  have a0 : u+1103≤t+486 := by
    apply Decidable.byContradiction
    intro c
    exact b.reject g (k:=0) (by unfold moment;unfold u at c;omega) (by unfold moment;omega)
  let k := (t+486-(u+1103))/speed
  have l : moment (lead a m+17) k≤t+486 ∧ t+486<moment (lead a m+17) (k+1) := by
    unfold k moment speed u;unfold u at a0;omega
  have w : t+587≤moment (lead a m+17) k+10598 := by
    apply Decidable.byContradiction
    intro c
    exact b.reject g l.2 (by unfold moment speed at *;omega)
  exact ⟨k,b.match g l.1 w⟩

def rings (a m t : Nat) := ∃k,t=lead a m+14487+26734*k

theorem permitted (a m t : Nat) (v : Bool) :
    accepted (lead a m+17) (Retry.initial v) t ↔ v=false ∧ rings a m t := by
  constructor
  · rintro ⟨k,rfl,h⟩
    rw [phase.initial] at h
    cases v
    · refine ⟨rfl,k/2,?_⟩
      have a : k%2≠0 := by intro e;simp [e] at h
      unfold moment speed
      omega
    simp at h
  rintro ⟨rfl,k,rfl⟩
  refine ⟨2*k+1,by unfold moment speed;omega,?_⟩
  rw [phase.initial]
  simp [show (2*k+1)%2=1 by omega]

theorem Journey.signal (h : Journey x a m v) (e : m%2=0) (t : Nat) :
    (lamp.fires (run x t) ↔ v=false ∧ rings a m t) ∧
    (watch x t ↔ v=false ∧ rings a m t) := by
  rw [←permitted]
  exact ⟨⟨fun u => h.report e (lamp.confirmed u),(h.operates e).emit⟩,
    ⟨h.report e,fun z => lamp.confirmed ((h.operates e).emit z)⟩⟩

theorem Journey.packet (h : Journey x a m v) (e : m%2=0) (k : Nat) :
    let y := run x (lead a m+speed*k+13)
    y 2=(!(!v && decide (k%2=1))) ∧ Has y 3 4 (if v then 6 else 3) := by
  have b := ((h.sent e).each k).sent
  rw [Twin.after,←run_add,←run_add] at b
  have z := Arrival.word b
  dsimp only
  rw [phase.initial] at z
  have w : k%2=0 ∨ k%2=1 := by omega
  cases v <;> rcases w with w | w <;> simpa [w,pulse] using z

end Retry
end Rule30.MovingReel
