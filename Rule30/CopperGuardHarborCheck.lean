import Rule30.CopperGuardHarborSeal

/-! A terminating test for a proposed finite witness. A positive
witness reaches code 3. A negative witness reaches one particular
absorbing seal. Failure of this test makes no claim. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
variable {z k : Nat} {b : Bool}


def scan (z : Nat) : Nat → Nat
  | 0 => z%2^33
  | k+1 => if z%32=19 then scan (Quick.Decade.next z) k else 0

def Check (z k : Nat) (b : Bool) :=
  z%4=3 ∧ if b then scan z k%32=3 else scan z k=0xe35fb173

instance (z k : Nat) (b : Bool) : Decidable (Check z k b) := by
  unfold Check
  infer_instance

theorem pack (z m : Nat) : word (row z) 1 m=z%2^m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases e : j<m
  · rw [word_bit _ _ e,row,Quick.Decade.east,decide_eq_true e,Bool.true_and]
  rw [decide_eq_false e,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem load (h : z%4=3) : Boot (row z) := by
  constructor
  · intro i l
    rw [row,packed,if_pos l,Int.zero_sub]
  change word (row z) 1 5%4=3
  rw [pack];omega

theorem valid (h : z%4=3) : Quick.Ready z := by
  have e (i : Nat) (l : i<2) : z.testBit i=(3:Nat).testBit i := by
    have u := congrArg (fun x : Nat => x.testBit i) (show z%2^2=3 from h)
    dsimp only at u
    rwa [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at u
  rw [Quick.Ready,e 0 (by decide),e 1 (by decide)]
  exact ⟨rfl,fun u => by cases u⟩

theorem code (h : z%4=3) (k : Nat) : gate (row z) k=round z k%32 := by
  change word (run (row z) (10*k)) 1 5=_
  rw [Quick.Decade.full (valid h),pack]

theorem tap (z k : Nat) : round z (k+1)=round (Quick.Decade.next z) k := by
  induction k with
  | zero => rfl
  | succ j ih => rw [round,ih];rfl

theorem scanned (h : scan z k≠0) :
    (∀j<k,round z j%32=19) ∧ scan z k=round z k%2^33 := by
  induction k generalizing z with
  | zero => exact ⟨fun _ e => by omega,rfl⟩
  | succ k ih =>
    rw [scan] at h ⊢
    split at h
    next e =>
      obtain ⟨u,w⟩ := ih h
      rw [tap,if_pos e,w]
      refine ⟨?_,rfl⟩
      intro j l
      cases j with
      | zero => exact e
      | succ j => rw [tap]; exact u _ (by omega)
    contradiction

theorem Check.misses (h : Check z k b) : Misses (row z) k := by
  have q : scan z k≠0 := by
    have v := h.2
    split at v <;> omega
  intro i l
  rw [code h.1]
  exact (scanned q).1 i l

theorem Check.hit (h : Check z k true) : FirstPair (row z) 1 (10*k+6) := by
  have q : scan z k%32=3 := h.2
  rw [(scanned (show scan z k≠0 by omega)).2] at q
  have m : gate (row z) k=3 := by rw [code h.1];omega
  have v := (load h.1).shift (k:=k) ⟨h.misses,by omega⟩
  rw [m] at v
  exact v

theorem Check.seal (h : Check z k false) : Seal (run (row z) (10*k)) := by
  have q : scan z k=0xe35fb173 := h.2
  rw [(scanned (show scan z k≠0 by omega)).2] at q
  rw [Quick.Decade.full (valid h.1),Seal,pack]
  refine ⟨by unfold block;omega,?_⟩
  have v := congrArg (fun x : Nat => x.testBit 31) q
  dsimp only at v
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 31<33),Bool.true_and] at v
  rw [row,show (32:Int)=1+↑(31:Nat) by decide,Quick.Decade.east,v]
  rfl

theorem Check.silent (h : Check z k false) : Quiet (row z) :=
  (load h.1).closed h.misses h.seal

theorem Check.exact (h : Check z k b) :
    (Quiet (row z) ↔ b=false) ∧
    (∀t,FirstPair (row z) 1 t ↔ b=true ∧ t=10*k+6) := by
  cases b
  · exact ⟨⟨fun _ => rfl,fun _ => h.silent⟩,
      fun _ => ⟨fun r => False.elim (h.silent _ r.1),fun r => by cases r.1⟩⟩
  have r := h.hit
  refine ⟨⟨fun q => False.elim (q _ r.1),fun v => by contradiction⟩,?_⟩
  intro t
  constructor
  · intro g
    have h1 := Nat.le_of_not_gt fun l => g.2 _ l r.1
    have h2 := Nat.le_of_not_gt fun l => r.2 _ l g.1
    exact ⟨rfl,by omega⟩
  rintro ⟨_,rfl⟩
  exact r

end Rule30.Copper.GuardHarbor
