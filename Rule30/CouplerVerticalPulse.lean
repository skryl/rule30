import Rule30.CouplerVerticalTable

/-! Establish the stationary trace and its phase before the
first deviation, for all exteriors of any normal packet. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Vertical

variable {x y : Row} {a : Stage} {c : Bool} {ds : List Stage} {t w : Nat}

private theorem bit (h : a.holds x (-82)) (e : output a c=true) : x (-30)=c := by
  rw [output,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  obtain ⟨v,m,g⟩ := h
  exact (g 51 e.1).symm.trans (beq_iff_eq.mp (e.2 v m))

private theorem path (l : Lower x (-82) t) (h : a.holds x (-82)) (q : follow t a ds w=true)
    (j : Nat) (u : j≤ds.length) : run x j (-30)=w.testBit j := by
  induction ds generalizing t w x a j with
  | nil =>
    rw [follow] at q
    rw [show j=0 by simpa using u,run]
    exact bit h q
  | cons r rs ih =>
    rw [follow,Bool.and_eq_true,Bool.and_eq_true] at q
    cases j with
    | zero => exact bit h q.1.1
    | succ j =>
      obtain ⟨_,l,g⟩ := Stage.advance l h q.1.2
      have f := ih l g q.2 j (by simpa using u)
      rw [Nat.testBit_shiftRight] at f
      rw [show j+1=1+j by omega,run_add]
      exact f

theorem forced (p : Pulse x 0) (j : Nat) (u : j≤134) :
    run x j (-30)=readings.testBit j := by
  have r : Lower x (-82) 0 := p.1.west.west.phase (by decide)
  have l : Has x (-82+1) 82 0x168746ec367964b51329c := by
    have b : ∀ i : Fin 82, (0x168746ec367964b51329c:Nat).testBit i.val=
        ground 11 (81-i.val) := by decide +kernel
    intro i hi
    rw [show (-82:Int)+1+↑i=0-↑(81-i:Nat) by omega,p.1]
    exact b ⟨i,hi⟩
  have g := p.2
  rw [show (0:Int)+1= -82+1+↑(82:Nat) by decide] at g
  have e : entry.holds x (-82) := ⟨2,by decide,l.append g⟩
  exact path r e checked j (by rw [duration];exact u)

theorem onClock (l : trace y 0 4 72) (p : Pulse (run y 72) 0)
    (u : Nat) (h : u<143) : run y u (-30)=ground (4+u) 30 := by
  by_cases b : u<72
  · exact (l.1 u b).1 30
  obtain ⟨j,rfl⟩ : ∃ j, u=72+j := ⟨u-72,by omega⟩
  rw [run_add,forced p _ (by omega)]
  have f : ∀ k : Fin 71, readings.testBit k.val=ground (4+(72+k.val)) 30 :=
    by decide +kernel
  exact f ⟨j,by omega⟩

theorem marked (p : Pulse (run y 72) 0) (j : Nat) (u : j<116) :
    run y (91+j) (-30)=marker.testBit j := by
  rw [show 91+j=72+(19+j) by omega,run_add,forced p _ (by omega),
    ←Nat.testBit_shiftRight,show readings >>> 19=marker by decide +kernel]

end Vertical
end Rule30.Coupler
