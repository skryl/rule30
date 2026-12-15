import Rule30.WatchHeadCanalPrimeWire

/-! All sixteen near-station histories. High locks the route.
Low forces a local first trip in either seven or twenty ticks.
The local trip alone need not be a regenerating packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire

private theorem hotFirst {t z k : Nat} (b : Int)
    (h : inspect hot k t z=true) : First (lay b t z) b k := by
  obtain ⟨a,y,e,r⟩ := inspected h b
  refine ⟨?_,fun i l => (a.1 i l).2⟩
  rw [r,hit,(lower _ _ _).current,top]
  simpa [hot] using e

variable (n : Nat) (w : Chime.Input)

theorem localControl :
    let y := station n w
    let b := site n
    number (packet b y)=observed w ∧ accepts (packet b y)=true ∧
    (y (b+6)=false ↔ w=Chime.key) ∧
    Off (force n w true) b ∧ First (force n w false) b (delay w) := by
  obtain ⟨z,h,e⟩ := arrive n w
  simp only [verifyAt,Bool.and_eq_true,beq_iff_eq] at h
  dsimp only
  rw [force,force,e,show site n+6=site n+1+↑(5:Nat) by omega,
    Chime.set,Chime.set,upper]
  have r : packet (site n) (lay (site n) 1148 z)=bits z := by
    rw [packet,bits,Prime.read,
      show site n+4=site n+1+↑(3:Nat) by omega,upper,
      show site n+5=site n+1+↑(4:Nat) by omega,upper,
      show site n+6=site n+1+↑(5:Nat) by omega,upper,
      show site n+7=site n+1+↑(6:Nat) by omega,upper,
      show site n+8=site n+1+↑(7:Nat) by omega,upper]
  rw [r,h.1.1.2]
  exact ⟨h.1.1.1.1,h.1.1.1.2,by simp,Canal.silent h.1.2 _,hotFirst _ h.2⟩

theorem timing : station n w=Chime.history n w 1148 := by
  rw [Chime.history,Chime.splice,if_neg (by decide)]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem localPrime :
    contact (station n Chime.key) (site n) := by
  have p : inspect (fun _ z => z%65536==0x30db) 1148 0 (Chime.seed true)=true := by
    decide +kernel
  obtain ⟨a,z,h,g⟩ := inspected p (site n)
  rw [timing,Chime.ordinaryRoute,Chime.board]
  refine ⟨a.2.phase (by decide),?_⟩
  have e : z%2^16=0x30db := beq_iff_eq.mp h
  intro i l
  rw [g,upper,←e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
