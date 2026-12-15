import Rule30.CompassQueueFlareRetryRun

/-! Two adjacent words on a moving interval record the successful
trial. The checks below are periodic, for every ordinary tick on
the corresponding rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Tag
open Watched.Control.Motion.Vault.Ray (hop walk)
open Fast (Top)
open Center.Reverse (word)
open Ruler (frame)

def read (x : Nat) := ((x>>>14)%256==0xaf,x%16384==0x1420)
def expected (a b : Bool) (t : Nat) := (a && t%32==0,!a && b && t%1024==790)

def check (a b : Bool) (z : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => x==z
  | k+1,x,t => (read x==expected a b t) && check a b z k (hop x) (t+1)

theorem sound {a b : Bool} {z x t k : Nat} (h : check a b z k x t=true) :
    walk x k=z ∧ ∀ i<k,read (walk x i)=expected a b (t+i) := by
  induction k generalizing x t with
  | zero =>
    rw [check,beq_iff_eq] at h
    exact ⟨h,by intro i l;omega⟩
  | succ k ih =>
    rw [check,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨q,f⟩ := ih h.2
    have p (i : Nat) : walk x (i+1)=walk (hop x) i := by
      rw [Nat.add_comm,Beacon.add]
      rfl
    refine ⟨(p k).trans q,?_⟩
    intro i g
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [p,f _ (by omega),show t+1+i=t+(i+1) by omega]

theorem traces {a b : Bool} {z m : Nat} (g : 0<m)
    (h : check a b z (1024*m) z 0=true) (t : Nat) :
    read (walk z t)=expected a b t := by
  obtain ⟨q,f⟩ := sound h
  have period (k : Nat) : walk z (1024*m*k)=z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Beacon.add,ih,q]
  have r := Nat.mod_lt t (show 0<1024*m by omega)
  have e := Nat.div_add_mod t (1024*m)
  conv => lhs;rw [←e,Beacon.add,period,f _ r]
  rw [Nat.zero_add,expected,expected]
  have eq : t=(1024*(m*(t/(1024*m))))+t%(1024*m) := by rw [←Nat.mul_assoc,e]
  rw [show t%(1024*m)%32=t%32 by omega,show t%(1024*m)%1024=t%1024 by omega]

def ordinary (a b : Bool) := fuel a b>>>11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4500000 in
theorem valid (a b : Bool) :
    check a b (ordinary a b) (1024*(if a then 2 else 1)) (ordinary a b) 0=true := by
  cases a <;> cases b <;> decide +kernel

def pair (x : Row) (r : Int) :=
  (word x (r+14) 8==0xaf,word x r 14==0x1420)

def track (x : Row) (r : Int) (t : Nat) := pair (run x t) (r+↑t)
def fires (x : Row) (r : Int) := (pair x r).1 || (pair x r).2

theorem sample {x : Row} {r : Int} {z : Nat} (h : Top x r z) (t : Nat) :
    track x r t=read (walk z t) := by
  have g : Top (run x t) (r+↑t) (walk z t) := by
    intro i
    rw [show r+↑t+↑i=r+↑i+↑t by omega]
    exact h.run t i
  rw [track,pair,read,show r+↑t+14=r+↑t+↑(14:Nat) from rfl,
    Rounds.packed (g.higher 14),Rounds.packed g]

theorem physical (n : Nat) (a b : Bool) (t : Nat) :
    track (board n a b) (site n+11) t=expected a b t := by
  have h : Top (board n a b) (site n+11) (ordinary a b) := (top n a b).higher 11
  rw [sample h]
  exact traces (m:=if a then 2 else 1) (by cases a <;> decide) (valid a b) t

theorem alarm (n : Nat) (a b : Bool) (t : Nat) :
    fires (run (board n a b) t) (site n+11+↑t) ↔
      (a=true ∧ t%32=0) ∨ (a=false ∧ b=true ∧ t%1024=790) := by
  change ((track _ _ _).1 || (track _ _ _).2)=true ↔ _
  rw [physical,expected]
  simp [and_assoc]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Tag
