import Rule30.WatchHeadCanalTable

/-! A sixteen-cell packet on the ordinary medium. The entire suffix
above it is free. A station 41 sites to the west receives the same
packet on the very first tick its pair reads 01. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def Pulse (x : Row) (b : Int) := Lower x b 11 ∧ Has x (b+1) 16 0xadb

variable {x : Row} {b : Int}

theorem Pulse.now (p : Pulse x b) : hit x b :=
  ⟨p.1.current,by simpa only [Int.natCast_zero,Int.add_zero] using (p.2 0 (by decide)).symm⟩

theorem Pulse.ready (p : Pulse x b) : start.holds x (b-41) := by
  have a : ∀ i : Fin 41, (0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
    by decide +kernel
  have l : Has x (b-41+1) 41 0xb43a3761b3 := by
    intro i hi
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,p.1]
    exact a ⟨i,hi⟩
  have u := p.2
  rw [show b+1=b-41+1+↑(41:Nat) by omega] at u
  exact ⟨2,by decide,l.append u⟩

theorem Pulse.transfer (p : Pulse x b) :
    trace x (b-41) 12 129 ∧ Pulse (run x 129) (b-41) := by
  have a := verified p.1.west p.ready crossed
  rw [width] at a
  exact ⟨a.1,a.1.2.phase (by decide),a.2⟩

theorem trace.dark {t k : Nat} (h : trace x b t k) (j : Nat) :
    ∀ u<k, ¬hit (run x u) (b-41*↑j) := by
  intro u l
  cases j with
  | zero => simpa using (h.1 _ l).2
  | succ j => exact (h.1 _ l).1.far j

theorem Pulse.arrival (p : Pulse x b) (n : Nat) :
    First x (b-41*↑n) (129*n) ∧ Pulse (run x (129*n)) (b-41*↑n) := by
  induction n generalizing x b with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero]
    exact ⟨⟨p.now,fun i l => by omega⟩,p⟩
  | succ n ih =>
    obtain ⟨q,f⟩ := p.transfer
    obtain ⟨⟨a,r⟩,v⟩ := ih f
    rw [show b-41*↑(n+1:Nat)=b-41-41*↑n by omega,show 129*(n+1)=129+129*n by omega,
      run_add]
    refine ⟨⟨?_,?_⟩,v⟩
    · rwa [run_add]
    intro i l
    by_cases h : i<129
    · exact q.dark n _ h
    rw [show i=129+(i-129) by omega,run_add]
    exact r _ (by omega)

theorem deliver {t k : Nat} (h : trace x b t k) (p : Pulse (run x k) b) (n : Nat) :
    First x (b-41*↑n) (k+129*n) ∧ Pulse (run x (k+129*n)) (b-41*↑n) := by
  obtain ⟨⟨a,r⟩,v⟩ := p.arrival n
  rw [run_add]
  refine ⟨⟨?_,?_⟩,v⟩
  · rwa [run_add]
  intro i l
  by_cases g : i<k
  · exact h.dark n _ g
  rw [show i=k+(i-k) by omega,run_add]
  exact r _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
