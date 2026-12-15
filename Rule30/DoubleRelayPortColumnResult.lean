import Rule30.DoubleRelayPortColumnCode
import Rule30.DoubleRelayPortDelay
import Rule30.DoubleTapePentColumnWindow

/-! An eleven-bit temporal word at a single fixed site gives exactly the
empty-queue reports, including the loading phase and all later passes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open PeriodTest
open Beat (trace)

def live := Stream.input (board 1) 1
def finite := Stream.input (board 1) 2
def complete (f : Nat → Bool) (t : Nat) := 10≤t ∧ Beat.reads false f (t-10)

theorem checked (a : Phase) : Checked (board a) := fun i =>
  ⟨_,check (control a i)⟩

theorem events (a : Phase) (q : State) (t : Nat) :
    complete (trace (Stream.input (board a) q)) t ↔
      ∃ i,t=6566*i+1260 ∧ state a q (i+1)=0 := by
  change 10≤t ∧ Beat.alarm _ (t-10) ↔ _
  rw [(checked a).events]
  constructor
  · rintro ⟨l,i,d,h⟩
    exact ⟨i,by omega,h⟩
  rintro ⟨i,d,h⟩
  exact ⟨by omega,i,by omega,h⟩

theorem correct {a : Phase} {s : State} (h : allowed a s=true) :
    Halts CTS.next CTS.halted (CTS.initial (source a) (word s)) ↔
      ∃ t,complete (trace ((encoder a).row (word s))) t := by
  rw [Relay.correct h,installed]
  constructor
  · rintro ⟨u,r⟩
    obtain ⟨i,_,e⟩ := (Relay.events _ _ _ _).mp r
    exact ⟨_,(events _ _ _).mpr ⟨i,rfl,e⟩⟩
  rintro ⟨t,w⟩
  obtain ⟨i,_,e⟩ := (events _ _ _).mp w
  exact ⟨_,(Relay.events _ _ _ _).mpr ⟨i,rfl,e⟩⟩

theorem cycle (i : Nat) : state 1 1 i=loop (4+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : control 1 i=phase (4+i) := by
      apply Fin.ext;unfold control phase;dsimp;omega
    rw [recur,ih,e,stepLoop,←Nat.add_assoc]

theorem stops (i : Nat) : state 1 2 (i+2)=0 := by
  induction i with
  | zero =>
    rw [show 0+2=1+1 by rfl,recur,recur];rfl
  | succ i ih =>
    rw [show i+1+2=i+2+1 by omega,recur,ih]
    exact (show ∀ p : Phase,action p 0=0 by decide) _

theorem stopped (i : Nat) : state 1 2 (i+1)=0 ↔ 1≤i := by
  cases i with
  | zero => rw [recur];exact iff_of_false (by change (1:State)≠0;decide) (by decide)
  | succ i => exact iff_of_true (stops i) (by omega)

theorem silent (t : Nat) : ¬complete (trace live) t := by
  rw [live,events]
  rintro ⟨i,_,e⟩
  rw [cycle] at e
  exact nonzero _ e

theorem exhausted (t : Nat) : complete (trace finite) t ↔ ∃ n,t=7826+6566*n := by
  rw [finite,events]
  simp only [stopped]
  constructor
  · rintro ⟨i,d,k⟩
    exact ⟨i-1,by omega⟩
  rintro ⟨n,d⟩
  exact ⟨n+1,by omega,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
