import Rule30.BobbinLogicTailPrimeEpochSwitchTower

/-!
Compile any finite sequence of conditional holds and flips into a
finite prefix of the initial row. All programs start at the same
time. Every site from the final target onwards is free, and unused
suffixes need no padding. The compilation uses bounded phase search.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

variable {s a b : Tape} {d m n k j q : Nat} {R : Nat → Nat}

/-- Two loads agreeing *strictly below* a target give the same
    change of that bit between any two times. -/
theorem toggle_same (h : Same n a b) (t u : Nat) :
    (data false a t n ^^ data false a u n)=(data false b t n ^^ data false b u n) := by
  have e (v : Nat) : data false a v n=data false b v n ↔ Same (n+1) a b := by
    rw [←retained false a b v (n+1)]
    refine ⟨fun g i l => ?_,fun g => g n (by omega)⟩
    by_cases p : i=n
    · rwa [p]
    exact (retained false a b v n).mpr h i (by omega)
  exact (show ∀w x y z : Bool, (w=y ↔ x=z) → (w ^^ x)=(y ^^ z)
    by decide) _ _ _ _ ((e t).trans (e u).symm)

theorem Tower.change_same (h : Tower s d R) (l : j<n)
    (e : Same (R n) a b) (t : Nat) :
    Chain.changed (bank a R) j t=Chain.changed (bank b R) j t := by
  have q : Same (R (j+1)) a b := fun i m => e i (Nat.lt_of_lt_of_le m (h.order l))
  exact toggle_same q (time (stage (t+Chain.delay j))) (time (stage (t+Chain.delay (j+1))))

def program (s : Tape) (q : Nat) := visit false s (16*q)
def cut (s : Tape) (n : Nat) (tail : Tape) : Tape := fun i =>
  if i<n then s i else tail (i-n)

theorem cut_prefix (a : Tape) (n : Nat) (tail : Tape) :
    Same n (cut a n tail) a := fun _ l => if_pos l

theorem cut_tail (a : Tape) (n : Nat) (tail : Tape) (j : Nat) :
    cut a n tail (n+j)=tail j := by
  simp [cut,Nat.add_sub_cancel_left,show ¬n+j<n by omega]

theorem program_stage (s : Tape) (q t : Nat) :
    visit false (program s q) (stage t)=visit false s (stage (q+t)) := by
  rw [program,←iterate,show stage t+16*q=stage (q+t) by unfold stage;omega]

theorem program_change (s : Tape) (R : Nat → Nat) (q i : Nat) :
    Chain.changed (bank (program s q) R) i 0=Chain.changed (bank s R) i q := by
  simp only [Chain.changed,Chain.view,bank,program_stage,Nat.zero_add]

theorem read_same (h : Same 7 a b) : read a=read b := by
  rw [read,read,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide)]

theorem Tower.reset (h : Tower s d R) (q : Nat) :
    read (program s q)=initial false := by
  have e := follows h.start (0+16*q)
  rw [repeats,Nat.zero_add] at e
  exact e

/-- Pick a canonical phase of the reference orbit. The phase
    specifies initial cells only and will never steer a probe. -/
def Code (s : Tape) (R : Nat → Nat) (n : Nat) (u : Nat → Bool) (q : Nat) :=
  q<2^n ∧ Chain.Past (bank s R) n q u

theorem Tower.encode (h : Tower s d R) (n : Nat) (u : Nat → Bool) :
    ∃q,Code s R n u q := by
  obtain ⟨q,l,e⟩ := (Chain.decisions h.digits).find n (fun j => u j.val)
  exact ⟨q,l,fun j a => congrFun e ⟨j,a⟩⟩

/-- The same finite prefix works for arbitrary following data,
    including a common blank exterior directly after the prefix. -/
theorem Tower.compile (h : Tower s d R) (n : Nat) (u : Nat → Bool) :
    ∃q<2^n,∀tail,
      let w := cut (program s q) (R n) tail
      read w=initial false ∧
      (∀j,w (R n+j)=tail j) ∧ Chain.Past (bank w R) n 0 u := by
  obtain ⟨q,l,e⟩ := h.encode n u
  refine ⟨q,l,fun tail => ?_⟩
  have a := cut_prefix (program s q) (R n) tail
  have b : 7≤R n := h.low ▸ h.order (Nat.zero_le n)
  refine ⟨(read_same (fun i v => a i (by omega))).trans (h.reset q),cut_tail _ _ _,?_⟩
  intro j v
  exact (h.change_same v a 0).trans ((program_change s R q j).trans (e j v))

/-- Prefixes are compatible under extension of the program. -/
theorem Tower.compatible (h : Tower s d R) (n p q : Nat)
    (e : ∀j<n,Chain.changed (bank s R) j p=Chain.changed (bank s R) j q) :
    Same (R n) (program s p) (program s q) := by
  have a : p%2^n=q%2^n := ((Chain.decisions h.digits).exact n p q).mp
    (by funext j;exact e _ j.isLt)
  have b (t k : Nat) : Same (R n) (program s (t+2^n*k)) (program s t) := by
    induction k with
    | zero => simp only [Nat.mul_zero,Nat.add_zero];exact fun _ _ => rfl
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,program,show 16*(t+2^n*k+2^n)=
        16*(t+2^n*k)+2^(4+n) by rw [Nat.mul_add 16 _ (2^n),Nat.pow_add]]
      exact ((h.level n).during _).1.trans ih
  have c (t : Nat) : Same (R n) (program s t) (program s (t%2^n)) := by
    have r := b (t%2^n) (t/2^n)
    rwa [Nat.mod_add_div] at r
  have z := c p
  rw [a] at z
  exact z.trans (fun j l => (c q j l).symm)

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
