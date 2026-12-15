import Rule30.CompassBellCrestTempoFieldCarryRondoControls

/-! Step the returning flag down the 41-site line. Every fresh station receives a recognizable literal copy at a known offset in its own crossing. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

def Arrival (x : Row) (b : Int) (T : Nat) :=
  (∀ t<T,∃p,Lower (run x t) b p) ∧ Pulse (run x T) b

def First (x : Row) (b : Int) (T : Nat) :=
  pins b (run x T)=key ∧ ∀ t<T,pins b (run x t)≠key

variable {x : Row} {b : Int} {p T t : Nat}

theorem initial (a : trace x b p T) (h : Pulse (run x T) b) : Arrival x b T :=
  ⟨fun i l => ⟨_,(a.1 i l).1⟩,h⟩

theorem Arrival.down (a : Arrival x b T) : Arrival x (b-41) (T+129) := by
  obtain ⟨r,q⟩ := a.2.transfer
  rw [Arrival,run_add]
  refine ⟨?_,q⟩
  intro i l
  by_cases h : i<T
  · obtain ⟨_,e⟩ := a.1 i h
    exact ⟨_,e.west⟩
  rw [show i=T+(i-T) by omega,run_add]
  exact ⟨_,(r.1 _ (by omega)).1⟩

theorem Arrival.travel (a : Arrival x b T) (n : Nat) :
    Arrival x (b-41*↑n) (T+129*n) := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega,
      show T+129*(n+1)=T+129*n+129 by omega]
    exact ih.down

theorem Arrival.first (a : Arrival x (b+41) T) : First x b (T+24) := by
  rw [First,run_add]
  refine ⟨contact a.2,?_⟩
  intro i l
  by_cases h : i<T
  · obtain ⟨_,q⟩ := a.1 i h
    exact missing q
  rw [show i=T+(i-T) by omega,run_add]
  exact before a.2 (by omega)

theorem Arrival.report (a : Arrival x (b+41) T) :
    Canal.First x b (T+129) ∧ Pulse (run x (T+129)) b := by
  have d := a.down
  rw [show b+41-41=b by omega] at d
  refine ⟨⟨d.2.now,?_⟩,d.2⟩
  intro i l
  by_cases h : i<T
  · obtain ⟨_,u⟩ := a.1 i h
    simpa using u.behind
  have v := a.2.transfer.1.1 (i-T) (by omega)
  rw [show i=T+(i-T) by omega,run_add]
  simpa using v.2

def modified (x : Row) (b : Int) (T : Nat) (w : Input) := assign b w (run x (T+24))

theorem Arrival.switch (a : Arrival x (b+41) T) (w : Input) :
    let y := modified x b T w
    pins b y=w ∧
    (w=key → y=run x (T+24) ∧ Pulse (run y 105) b) ∧
    (w≠key → Off y b) := by
  refine ⟨literal ..,?_,?_⟩
  · rintro rfl
    have r : modified x b T key=run x (T+24) := natural a.first.1
    exact ⟨r,by rw [r,←run_add,show T+24+105=T+129 by omega];exact a.report.2⟩
  intro h
  rw [modified,run_add]
  exact lock a.2 h

theorem Arrival.recurrent (a : Arrival x b T) (n : Nat) :
    let target := b-41*↑(n+1:Nat)
    let epoch := T+129*n
    First x target (epoch+24) ∧ Pulse (run x (epoch+129)) target ∧
    ∀w,w≠key → Off (modified x target epoch w) target := by
  dsimp only
  have r := a.travel n
  rw [show b-41*↑n=b-41*↑(n+1:Nat)+41 by omega] at r
  exact ⟨r.first,r.report.2,fun w => (r.switch w).2.2⟩

end Rule30.ForwardLoom.Rondo
