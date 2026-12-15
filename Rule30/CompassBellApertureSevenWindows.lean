import Rule30.CompassBellApertureSevenNeedle

namespace Rule30.Watched.Control.Seven.Edge

def sense : Nat → Motion.Program
  | 0 => Motion.pulses 6 62
  | j+1 => Motion.pulses 7 126 ++ sense j

theorem reading (j x : Nat) (l : ∀ i≤7*j, ¬alarm.fires (run (row x) i)) :
    run (row x) (7*j+6)=state 6 (Motion.result (sense j) x) := by
  induction j generalizing x with
  | zero =>
    have e : x.testBit 0=false := Bool.eq_false_iff.mpr
      (fun u => l 0 (by omega) ((gate x).mpr u))
    change run (row x) 6=_
    rw [row,run,run,run,run,run,run,run,one _ _ (fun _ => e)]
    iterate 5 rw [one _ _ (by intro;omega)]
    rfl
  | succ j ih =>
    have e : x.testBit 0=false := Bool.eq_false_iff.mpr
      (fun u => l 0 (by omega) ((gate x).mpr u))
    rw [show 7*(j+1)+6=7+(7*j+6) by omega,run_add,(pulse e).eq]
    apply ih
    intro i r
    rw [←(pulse e).eq,←run_add]
    exact l _ (by omega)

def pair (b : Bool) := if b then 2 else 0
def pattern (n x : Nat) := ∀ j<n, Motion.result (sense j) x%4=pair (decide (j+1<n))

theorem checkedAttempts {x n t : Nat} (a : First (row x) t) (l : 7*n≤t)
    (p : pattern n x) : Attempts (row x) n := by
  intro j h
  rw [reading j x (fun i q => a.2 _ (by omega)),edge,show (2:Int)=1+↑(1:Nat) by decide,right]
  have b := Match.same (n:=2) (p j h)
  rw [b 0 (by decide),b 1 (by decide)]
  cases decide (j+1<n) <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private theorem readFleet : ∀ j : Fin 10,
    Motion.check 1 2 (· == pair (decide (j.val+1<10)))
      (.push 15 brick :: sense j.val) ⟨32,[0x77c657c1]⟩=true := by decide +kernel

theorem Onward.last {x : Nat} (a : Onward x) : Attempts (row (extend x)) 10 := by
  have k : fleet.all (fun y => y%2^32==0x77c657c1)=true := by decide +kernel
  have b := beq_iff_eq.mp (List.all_eq_true.mp k _ a)
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ (2^38:Nat))] at b
  apply checkedAttempts (a.delayed 1) (by decide)
  intro j h
  obtain ⟨_,c⟩ := Motion.sound (x:=x) (p:=⟨32,[0x77c657c1]⟩)
    (List.mem_singleton.mpr b) (readFleet ⟨j,h⟩)
  exact beq_iff_eq.mp c

def reads : Nat → Nat → Bool
  | 0,_ => true
  | n+1,x => (act 5 x%4 == pair (decide (0<n))) && reads n (update x)

theorem reads_ok {n x : Nat} (h : reads n x=true) : pattern n x := by
  induction n generalizing x with
  | zero => intro i l;omega
  | succ n ih =>
    rw [reads,Bool.and_eq_true] at h
    intro i l
    cases i with
    | zero =>
      simp only [Nat.zero_add,Nat.succ_lt_succ_iff]
      exact beq_iff_eq.mp h.1
    | succ i =>
      simp only [Nat.succ_lt_succ_iff] at l ⊢
      exact ih h.2 i l

theorem firstSet : Attempts (dot 5) 203 := by
  have z : reads 203 (capture (dot 5) 1459)=true := by decide +kernel
  have a : First (row (capture (dot 5) 1459)) 1421 :=
    launches (initialDot (Nat.le_refl _)) 0
  intro i l
  rw [cone (capturedDot 1459) _ 1 (by omega),cone (capturedDot 1459) _ 2 (by omega)]
  exact checkedAttempts a (by decide : 7*203≤1421) (reads_ok z) i l

end Rule30.Watched.Control.Seven.Edge
