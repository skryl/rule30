import Rule30.WatchHeadCanalSafe

/-! The eastern half of a station, including all data above the
packet, can be followed by one exact word update per tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched (tick)

def lay (b : Int) (t z : Nat) : Row := fun i =>
  if i≤b then ground t (b-i).toNat else z.testBit (i-b-1).toNat

theorem lower (b : Int) (t z : Nat) : Lower (lay b t z) b t := by
  intro i
  rw [lay,if_pos (by omega),show (b-(b-↑i)).toNat=i by omega]

theorem upper (b : Int) (t z i : Nat) :
    lay b t z (b+1+↑i)=z.testBit i := by
  rw [lay,if_neg (by omega),show (b+1+↑i-b-1).toNat=i by omega]

theorem top (b : Int) (t z : Nat) : lay b t z (b+1)=z.testBit 0 := by
  simpa using upper b t z 0

variable {b : Int} {t z k : Nat}

theorem transfer (d : ¬hit (lay b t z) b) :
    step (lay b t z)=lay b (t+1) (tick (clock t) z) := by
  funext i
  by_cases l : i≤b
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=b-↑j := ⟨(b-i).toNat,by omega⟩
    rw [((lower b t z).next d),lower]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=b+1+↑j := ⟨(i-b-1).toNat,by omega⟩
  rw [upper,step,upper,show b+1+↑j+1=b+1+↑(j+1:Nat) by omega,upper]
  cases j with
  | zero => rw [show b+1+↑(0:Nat)-1=b by omega,(lower b t z).current,Watched.tick_zero]
  | succ j =>
    rw [show b+1+↑(j+1:Nat)-1=b+1+↑j by omega,upper,Watched.tick_next]

def inspect (ok : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,t,z => ok t z
  | k+1,t,z => (clock t || !z.testBit 0) && inspect ok k (t+1) (tick (clock t) z)

theorem inspected {ok : Nat → Nat → Bool} (q : inspect ok k t z=true) (b : Int) :
    trace (lay b t z) b t k ∧
    ∃ y, ok (t+k) y=true ∧ run (lay b t z) k=lay b (t+k) y := by
  induction k generalizing t z with
  | zero => exact ⟨⟨fun i l => by omega,lower _ _ _⟩,z,q,rfl⟩
  | succ k ih =>
    rw [inspect,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at q
    have d : ¬hit (lay b t z) b := by
      rw [hit,(lower b t z).current,top]
      rintro ⟨u,v⟩
      simp [u,v] at q
    obtain ⟨⟨a,c⟩,y,e,r⟩ := ih q.2
    have h (i : Nat) : run (lay b t z) (i+1)=run (lay b (t+1) (tick (clock t) z)) i := by
      rw [show i+1=1+i by omega,run_add,show run (lay b t z) 1=_ from transfer d]
    refine ⟨⟨?_,?_⟩,y,?_,?_⟩
    · intro i l
      cases i with
      | zero => exact ⟨lower _ _ _,d⟩
      | succ j =>
        rw [h,show t+(j+1)=t+1+j by omega]
        exact a _ (by omega)
    · rw [h,show t+(k+1)=t+1+k by omega]
      exact c
    · rwa [show t+(k+1)=t+1+k by omega]
    rw [h,show t+(k+1)=t+1+k by omega]
    exact r

def sends (t z : Nat) := (t%13==11) && (z%65536==0xadb)
def sleeps (t z : Nat) := decide (z%2048∈safe (t%13))

theorem signal (q : inspect sends k t z=true) (b : Int) :
    trace (lay b t z) b t k ∧ Pulse (run (lay b t z) k) b := by
  obtain ⟨a,y,e,r⟩ := inspected q b
  rw [sends,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at e
  refine ⟨a,a.2.phase e.1,?_⟩
  have c : y%2^16=0xadb := e.2
  intro i hi
  rw [r,upper,←c,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem silent (q : inspect sleeps k t z=true) (b : Int) : Off (lay b t z) b := by
  obtain ⟨a,y,e,r⟩ := inspected q b
  apply a.off
  rw [r]
  apply Locked.forever (t:=t+k)
  rw [sleeps,decide_eq_true_eq] at e
  refine ⟨lower _ _ _,y%2^11,e,?_⟩
  intro i hi
  rw [upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
