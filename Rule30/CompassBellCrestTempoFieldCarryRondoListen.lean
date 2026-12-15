import Rule30.CompassBellCrestTempoFieldCarryRondoDrain

/-! An incoming packet initiates a terminal move. It is the first time the receiver can read the active singleton even with no time or phase qualification. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

variable {x : Row} {b : Int} {T p i : Nat}

theorem dormant (a : Lower x (b+41) p) : ¬Signature x b := by
  have g : ∀r : Fin 13,¬∀k : Fin 7,
      (0x23:Nat).testBit k.val=Canal.ground r.val (40-k.val) := by decide +kernel
  have h := a.phase (u:=p%13) (by omega)
  have r := g ⟨p%13,by omega⟩
  intro v
  apply r
  intro k
  rw [v _ k.isLt,show b+1+↑k.val=b+41-↑(40-k.val:Nat) by omega,h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem prior (a : Pulse x (b+41)) (l : i<117) : ¬Signature (run x i) b := by
  have g : ∀i : Fin 117,(station i.val).bits<2^(station i.val).fixed ∧
      7≤(station i.val).fixed ∧ (station i.val).bits%128≠0x23 := by decide +kernel
  obtain ⟨h,u,v⟩ := g ⟨i,l⟩
  exact reject (low (stage a (by omega : i≤129)).2 h) u v

theorem Arrival.before (a : Arrival x (b+41) T) (l : i<T+117) : ¬Signature (run x i) b := by
  by_cases h : i<T
  · obtain ⟨_,r⟩ := a.1 i h
    exact dormant r
  rw [show i=T+(i-T) by omega,run_add]
  exact prior a.2 (by omega)

theorem Arrival.drains (a : Arrival x (b+41) T) :
    Drains (run x (T+117)) b ∧
    (∀i<T+117,¬Popped (run x i) b) ∧
    (∀i<T+117,¬Signature (run x i) b) :=
  ⟨by rw [run_add];exact terminalJob a.2,fun _ l p => a.before l p.signature,
    fun _ => a.before⟩

theorem Wired.drains (a : Wired x T) : Drains (run x (T+117)) 0 ∧
    (∀i<T+117,¬Popped (run x i) 0) ∧ (∀i<T+117,¬Signature (run x i) 0) :=
  Arrival.drains (b:=0) a.2.1

theorem seenLater (a : Wired x T) :
    run x (T+117) 5=false ∧ run x (T+119) 5=true := by
  obtain ⟨_,_,_,_,_,u,v,q,h⟩ := a.drains.1
  rw [u] at q
  rw [Ruler.frame,←run_add,show (↑(2:Nat):Int)=2 from rfl,v] at h
  exact ⟨q,h⟩

end Rule30.ForwardLoom.Rondo
