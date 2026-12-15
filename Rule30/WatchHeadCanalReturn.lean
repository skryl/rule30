import Rule30.CompassBellApertureSevenSoundPortLive
import Rule30.WatchHeadCanalPacket

/-! A finite physical condition at any time and any positive distance.
Six cells on the receiver side distinguish all thirteen phases. No
previous history of the transmitter or intermediate stations is used. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Return
open Packet
open Watched.Control.Seven.Edge.Sound

/-- The part of the medium between the sender and the receiver,
including the six-bit phase check at sites -5..0. -/
def Road (y : Row) (n : Nat) :=
  ∀ i : Nat,i≤41*n+5 → y (41*↑n-↑i)=ground 11 i

def Ready (y : Row) (n : Nat) := Road y n ∧ Has y (41*↑n+1) 16 0xadb

theorem offset (t n i : Nat) : ground t (41*n+i)=ground (t+n) i := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [show 41*(n+1)+i=41*n+i+41 by omega,ground,skew]
    exact (ih (t+1)).trans (by rw [show t+1+n=t+(n+1) by omega])


set_option maxHeartbeats 3000000 in
theorem phases (t s : Nat) (h : ∀ i : Fin 6,ground t i.val=ground s i.val) :
    t%13=s%13 := by
  have e : ∀ a b : Fin 13,(∀ i : Fin 6,ground a.val i.val=ground b.val i.val) →
      a.val=b.val := by decide +kernel
  apply e ⟨t%13,by omega⟩ ⟨s%13,by omega⟩
  simpa only [ground,field,Nat.mod_mod] using h

variable {x y : Row} {t n : Nat}

theorem matched (l : Lower y 0 t) (h : Road y n) : t%13=(11+n)%13 := by
  apply phases
  intro i
  rw [←l,←offset,←h _ (by omega)]
  congr 1
  omega


theorem launch (l : Lower y 0 t) (h : Ready y n) : Pulse y (41*↑n) := by
  have g := l.phase (matched l h.1)
  refine ⟨?_,h.2⟩
  intro i
  by_cases a : i≤41*n+5
  · exact h.1 i a
  obtain ⟨j,e⟩ : ∃j : Nat,i=41*n+j := ⟨i-41*n,by omega⟩
  rw [e,offset,show (41:Int)*↑n-↑(41*n+j:Nat)=0-↑j by omega,g]

theorem passage (h : Lower x 0 0) (q : Quiet x t) (s : Ready (run x t) n) :
    First x 0 (t+129*n) ∧ Pulse (run x (t+129*n)) 0 ∧ (t+129*n)%13=11 := by
  have l := q.lower h
  have phase := matched l s.1
  have g := (launch l s).arrival n
  rw [Int.sub_self] at g
  refine ⟨⟨?_,?_⟩,?_,by omega⟩
  · rw [run_add];exact g.1.1
  · intro i r
    by_cases a : i<t
    · exact mt (atZero _).mpr (q i a)
    rw [show i=t+(i-t) by omega,run_add]
    exact g.1.2 _ (by omega)
  rw [run_add]
  exact g.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Return
