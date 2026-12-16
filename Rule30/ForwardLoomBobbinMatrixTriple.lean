import Rule30.ForwardLoomBobbinMatrixReader

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Stripe (three broken ordinary changed rings)

theorem stable {w : Word} {t : Nat} (h : ∀i,i<t → ¬hit (run (board w) i) 0) :
    Lower (run (board w) t) 0 (11+t) := by
  induction t with
  | zero => exact pedestal w
  | succ t ih =>
    exact (ih (fun i l => h _ (by omega))).next (h _ (by omega))

theorem noThree {w : Word} (t : Nat) (h : ∀i,i<t+2 → ¬hit (run (board w) i) 0) :
    ¬three (board w) t := by
  rw [three,(stable (t:=t) (w:=w) (fun i l => h i (by omega))).current,
    (stable (t:=t+1) (w:=w) (fun i l => h i (by omega))).current,(stable h).current]
  have a := Stripe.ordinary ⟨t%13,by omega⟩
  simp only [clock] at a ⊢
  rw [show (11+t)%13=(11+t%13)%13 by omega,
    show (11+(t+1))%13=(11+(t%13+1))%13 by omega,
    show (11+(t+2))%13=(11+(t%13+2))%13 by omega]
  exact a

theorem triple {w : Word} {j : Nat} {m : Mask}
    (h : Event (board w) j m) (a : gate m=true) :
    three (board w) (date j m-1) ∧ ∀t,t<date j m-1 → ¬three (board w) t := by
  obtain ⟨⟨q,z⟩,p⟩ := h.here a
  have v := h.when a
  have l : 0<date j m ∧ date j m%13=0 := by
    split at v <;> omega
  refine ⟨⟨?_,?_,?_⟩,fun t s => noThree t (fun i k => z _ (by omega))⟩
  · rw [(stable (w:=w) (t:=date j m-1) (fun i r => z _ (by omega))).current,clock,
      show (11+(date j m-1))%13=10 by omega]
    rfl
  · rw [show date j m-1+1=date j m by omega]
    exact q.1
  rw [show date j m-1+2=date j m+1 by omega,run]
  exact changed p

theorem vertical (w : Word) : broken (board w) ↔ rings (board w) := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro no
    exact noThree t (fun i _ g => no ⟨i,g⟩) h
  intro g
  obtain ⟨j,h,a⟩ := (physical w).mp g
  exact ⟨_,(triple (found h) a).1⟩

theorem stationary {w : Word} (h : Domain w) :
    (broken (board w) ↔ Port.drains w) ∧ (broken (board w) ↔ reader (board w)) :=
  ⟨(vertical w).trans (exactAlarm h),(vertical w).trans (coupled h)⟩

theorem decision {v : Word} (a : padding v) (j : Nat) (m : Mask) :
    let w := form j m v
    (broken (board w) ↔ gate m=true) ∧
    (broken (board w) ↔ Port.drains w) ∧
    (broken (board w) ↔ reader (board w)) := by
  exact ⟨(vertical _).trans (result a j m),stationary (.inr ⟨j,m,v,a,rfl⟩)⟩

theorem independent (j : Nat) (m : Mask) :
    let w := form j m [false,false,false,false]
    broken (board w) ↔ Port.drains w := by
  exact (decision (v:=[false,false,false,false]) ⟨rfl,0,rfl⟩ j m).2.1

end Rule30.ForwardLoom.Bobbin.Matrix
