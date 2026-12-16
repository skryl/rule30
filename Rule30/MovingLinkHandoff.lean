import Rule30.WatchHeadCanalRun

/-! An ordinary orbit repairs the old marker and creates the same
marker one station farther east, at the same phase. A single input
bit selects a return packet instead. The eastern preparation extends
past the 31-cell marker. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def pilot := 0x517ce74a
def fuel := 0x6db004057e3f1f3a80b253d17ce74a
def seed (send : Bool) := if send then fuel ^^^ 2^27 else fuel

def Loaded (x : Row) (d : Int) (n z : Nat) :=
  Lower x d 3 ∧ Has x (d+1) n z

def Marked (x : Row) (d : Int) := Loaded x d 31 pilot

variable {x : Row} {d : Int} {n z : Nat}

theorem Loaded.replay (h : Loaded x d n z) (t : Nat) (j : Int) (e : j+↑t ≤ d+↑n) :
    run x t j = run (lay d 3 z) t j := by
  induction t generalizing j with
  | zero =>
    by_cases b : j≤d
    · obtain ⟨i,rfl⟩ : ∃ i : Nat, j=d-↑i := ⟨(d-j).toNat,by omega⟩
      rw [run,run,h.1,lower]
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=d+1+↑i := ⟨(j-d-1).toNat,by omega⟩
    rw [run,run,upper,h.2 _ (by omega)]
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Loaded.clean {k : Nat} (h : Loaded x d n z) (l : k≤n)
    (g : trace (lay d 3 z) d 3 k) : trace x d 3 k := by
  constructor
  · intro t b
    obtain ⟨u,v⟩ := g.1 t b
    constructor
    · intro i
      rw [h.replay _ _ (by omega),u]
    rw [hit,h.replay _ _ (by omega),h.replay _ _ (by omega)]
    exact v
  intro i
  rw [h.replay _ _ (by omega),g.2]

theorem Loaded.fires {k : Nat} (h : Loaded x d n z) (l : k+16≤n)
    (g : inspect sends k 3 z=true) :
    trace x d 3 k ∧ Pulse (run x k) d := by
  obtain ⟨u,v⟩ := signal g d
  refine ⟨h.clean (by omega) u,?_,?_⟩
  · intro i
    rw [h.replay _ _ (by omega),v.1]
  intro i a
  rw [h.replay _ _ (by omega)]
  exact v.2 _ a

theorem selected (h : Loaded x d 128 (seed true)) :
    trace x d 3 112 ∧ Pulse (run x 112) d := by
  exact h.fires (k:=112) (by decide) (by decide +kernel)

theorem present (h : Loaded x d 125 fuel) : Marked x d := by
  refine ⟨h.1,?_⟩
  intro i k
  have a : pilot=fuel%2^31 := by decide +kernel
  rw [a,Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and,h.2 _ (by omega)]

theorem damaged (h : Marked x d) : ¬Lower x (d+41) 2 := by
  intro v
  have a := h.2 30 (by decide)
  rw [show d+1+↑(30:Nat)=d+41-↑(10:Nat) by omega,v] at a
  exact absurd a (by decide +kernel)

private def landed (_ y : Nat) := y%2^72 == 0xa2f9ce94bb3b07397b

set_option maxHeartbeats 2000000 in
private theorem handoffTable : inspect landed 53 3 fuel=true := by decide +kernel

theorem renewed (h : Loaded x d 125 fuel) :
    trace x d 3 53 ∧ Marked (run x 53) (d+41) := by
  obtain ⟨u,y,a,b⟩ := inspected handoffTable d
  rw [landed,beq_iff_eq] at a
  have e (i : Nat) (l : i<72) :
      run x 53 (d+1+↑i)=(0xa2f9ce94bb3b07397b:Nat).testBit i := by
    rw [h.replay _ _ (by omega),b,upper,←a,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and]
  have tr := h.clean (by decide) u
  refine ⟨tr,?_,?_⟩
  · intro i
    by_cases l : i<41
    · have w : ∀ i : Fin 41,
          (0xa2f9ce94bb3b07397b:Nat).testBit (40-i.val)=ground 3 i.val := by
        decide +kernel
      rw [show d+41-↑i=d+1+↑(40-i:Nat) by omega,e _ (by omega)]
      exact w ⟨i,l⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=j+41 := ⟨i-41,by omega⟩
    rw [show d+41-↑(j+41:Nat)=d-↑j by omega,(tr.2.phase (u:=4) (by decide)),
      ground,ground,skew]
  intro i l
  have w : ∀ i : Fin 31, pilot.testBit i.val=
      (0xa2f9ce94bb3b07397b:Nat).testBit (41+i.val) := by decide +kernel
  rw [show d+41+1+↑i=d+1+↑(41+i:Nat) by omega,e _ (by omega)]
  exact w ⟨i,l⟩

end Rule30.MovingLink
