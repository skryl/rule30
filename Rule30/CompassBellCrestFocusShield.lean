import Rule30.CompassBellCrestFocusScope

/-!
A stronger invariant for a nine-bit starting region. At each
command the prefix 001001 is excluded. Prefixes of varying lengths
are extended on demand using both possible values for each new cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
open Packet Plan.Packed

def shield : Nat → List (Nat × Nat)
  | 0 => [(5,20),(6,4),(6,60),(7,92),(9,156),(9,284),(10,540),(11,1052),(12,2076),(13,4124)]
  | 1 => [(5,14),(5,22),(6,6),(9,294),(9,422),(9,486),(10,550),(10,742),(11,1062),(12,2086)]
  | 2 => [(5,10),(5,18),(6,34),(8,250),(9,58),(9,186),(9,378),(10,634),(11,1146)]
  | 3 => [(4,14),(5,22),(5,26),(6,42),(8,10),(8,74),(9,394),(10,650)]
  | 4 => [(4,3),(5,11),(7,27),(8,251),(9,219),(9,379)]
  | 5 => [(3,4),(5,24),(6,40),(8,8),(9,328),(10,584)]
  | 6 => [(2,2),(5,12),(7,28),(9,380),(10,1020)]
  | 7 => [(1,0),(5,23),(6,39),(9,263),(10,7)]
  | 8 => [(1,1),(2,2),(4,0),(6,56),(8,136),(9,8)]
  | 9 => [(1,0),(3,1),(6,13),(7,93),(8,29)]
  | 10 => [(1,1),(2,2),(6,20),(7,36),(7,68),(7,116)]
  | 11 => [(1,1),(6,46),(6,54),(7,86),(7,126),(8,22),(8,190),(9,406),(10,662),(11,150),(12,3222)]
  | 12 => [(6,19),(6,35),(7,3),(8,51),(9,243),(9,435),(10,499),(12,2035)]
  | _ => []

def jump (t k z : Nat) :=
  (decide (0<k) && (!clock t && z.testBit 0)) ||
    (shield ((t+1)%13)).any fun w =>
      decide (w.1+1≤k) && Packet.agree w.1 (sweepFrom t z) w.2
where
  sweepFrom (t z : Nat) := evolve (join 1 1 (clock t).toNat z) 1

def acceptsPrefix (t : Nat) : Nat → Nat → Nat → Bool
  | 0,k,z => jump t k z
  | d+1,k,z => jump t k z ||
      (acceptsPrefix t d (k+1) (join 1 k z 0) && acceptsPrefix t d (k+1) (join 1 k z 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certified : ∀ t : Fin 13,∀ w∈shield t.val,acceptsPrefix t.val 6 w.1 w.2=true := by
  decide +kernel

def Guard (x : Row) (b : Int) (t : Nat) :=
  ∃ w∈shield (t%13),Has x (b+1) w.1 w.2

variable {x : Row} {b : Int} {t k z : Nat}
theorem singleCell (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j e
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

theorem jumpOK (l : Lower x b t) (q : ¬hit x b) (h : Has x (b+1) k z)
    (p : jump (t%13) k z=true) : Guard (Rule30.step x) b (t+1) := by
  have c : clock (t%13)=x b := by rw [l.current];simp [clock]
  rw [jump,Bool.or_eq_true] at p
  rcases p with u|u
  · rw [Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',c] at u
    exact (q ⟨u.2.1,by simpa using ((h 0 u.1).symm.trans u.2.2)⟩).elim
  obtain ⟨w,f,g⟩ := List.any_eq_true.mp u
  rw [Bool.and_eq_true,decide_eq_true_eq,jump.sweepFrom,c] at g
  rw [show (t%13+1)%13=(t+1)%13 by omega] at f
  refine ⟨w,f,?_⟩
  exact (((singleCell x b).append h).after (m:=w.1) 1 (by omega)).replace (Nat.le_refl _) g.2

theorem acceptsPrefixOK (l : Lower x b t) (q : ¬hit x b) (h : Has x (b+1) k z) (d : Nat)
    (p : acceptsPrefix (t%13) d k z=true) : Guard (Rule30.step x) b (t+1) := by
  induction d generalizing k z with
  | zero => exact jumpOK l q h p
  | succ d ih =>
    rw [acceptsPrefix,Bool.or_eq_true,Bool.and_eq_true] at p
    rcases p with p|p
    · exact jumpOK l q h p
    apply ih (h.append (singleCell x _))
    cases x (b+1+↑k)
    · exact p.1
    exact p.2

theorem Guard.next (p : Guard x b t) (l : Lower x b t) (q : ¬hit x b) :
    Guard (Rule30.step x) b (t+1) := by
  obtain ⟨w,u,e⟩ := p
  exact acceptsPrefixOK l q e 6 (certified ⟨t%13,by omega⟩ _ u)

theorem Guard.later (g : Guard x b 0) (h : Start x b) (p : Quiet x b t) :
    Guard (Rule30.run x t) b t := by
  induction t with
  | zero => exact g
  | succ t ih =>
    have q := p.shorten (Nat.le_succ _)
    obtain ⟨_,v⟩ := stateAt h q
    exact (ih q).next v.1 (p _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
