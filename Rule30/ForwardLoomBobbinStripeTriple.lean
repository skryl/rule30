import Rule30.ForwardLoomBobbinStripeExamples

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! The first missing high at site zero completes three consecutive lows.
No phase comparison or counter is needed to test this word. -/
def three (x : Row) (t : Nat) :=
  run x t 0=false ∧ run x (t+1) 0=false ∧ run x (t+2) 0=false

def broken (x : Row) := ∃t,three x t
def signalTime (j : Nat) := 7487+11739*(j/5)

theorem stable {w : Word} {t : Nat} (h : ∀i,i<t → ¬hit (run (board w) i) 0) :
    Lower (run (board w) t) 0 (11+t) := by
  induction t with
  | zero => exact pedestal w
  | succ t ih =>
    exact (ih (fun i l => h _ (by omega))).next (h _ (by omega))

theorem ordinary : ∀k : Fin 13,
    ¬(clock (11+k.val)=false ∧ clock (11+(k.val+1))=false ∧ clock (11+(k.val+2))=false) :=
  by decide +kernel

theorem noThree {w : Word} (t : Nat) (h : ∀i,i<t+2 → ¬hit (run (board w) i) 0) :
    ¬three (board w) t := by
  rw [three,(stable (t:=t) (w:=w) (fun i l => h i (by omega))).current,
    (stable (t:=t+1) (w:=w) (fun i l => h i (by omega))).current,(stable h).current]
  have a := ordinary ⟨t%13,by omega⟩
  simp only [clock] at a ⊢
  rw [show (11+t)%13=(11+t%13)%13 by omega,
    show (11+(t+1))%13=(11+(t%13+1))%13 by omega,
    show (11+(t+2))%13=(11+(t%13+2))%13 by omega]
  exact a

theorem changed {x : Row} (h : Pulse x 0) : step x 0=false := by
  have m : x (0-1)=true := h.1 1
  rw [step,m,h.now.1,h.now.2]
  rfl

theorem triple {w : Word} {j : Nat} (h : Nearest w j) (a : j%5=3) :
    three (board w) (signalTime j) ∧ ∀t,t<signalTime j → ¬three (board w) t := by
  obtain ⟨⟨q,z⟩,p⟩ := h.ordered a
  unfold signalTime
  refine ⟨⟨?_,?_,?_⟩,fun t l => noThree t (fun i k => z _ (by omega))⟩
  · rw [(stable (w:=w) (t:=7487+11739*(j/5)) (fun i l => z i (by omega))).current,clock,
      show (11+(7487+11739*(j/5)))%13=10 by omega]
    rfl
  · rw [show 7487+11739*(j/5)+1=7488+11739*(j/5) by omega]
    exact q.1
  rw [show 7487+11739*(j/5)+2=7488+11739*(j/5)+1 by omega,run]
  exact changed p

theorem vertical (w : Word) : broken (board w) ↔ rings (board w) := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro no
    exact noThree t (fun i _ g => no ⟨i,g⟩) h
  intro g
  obtain ⟨j,h,a⟩ := (alarm w).mp g
  exact ⟨_,(triple h a).1⟩

theorem stationary {w : Word} (h : Domain w) :
    (broken (board w) ↔ Port.drains w) ∧ (broken (board w) ↔ reader (board w)) :=
  ⟨(vertical w).trans (exactAlarm h),(vertical w).trans (coupled h)⟩

end Rule30.ForwardLoom.Bobbin.Stripe
