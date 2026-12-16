import Rule30.CopperGuardSentinelVisit

/-!
On the installed row, a tail of the clock beginning at tap j
repeats after exactly 2^(j+1) strobes. The equality holds at
every ordinary Rule 30 tick, including ticks between strobes.
Even a single ray at the endpoint forces this full period.
The least ordinary period is P times the least strobe period.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open CTS (Program)
open Pulse (Word)

theorem periodTap (c : Clock) (j d : Nat) :
    (∀ n, c.row (d+n) (c.tap j)=c.row n (c.tap j)) ↔ 2^(j+1) ∣ d := by
  constructor
  · intro h
    by_cases z : d=0
    · rw [z];exact Nat.dvd_zero _
    let r := Gray.index (d-1)
    obtain ⟨u,f⟩ := Gray.boundary (d-1)
    have a : d=2^r*(2*u+1) := (Nat.sub_add_cancel (by omega : 1≤d)).symm.trans f
    by_cases b : j<r
    · rw [a]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 b) _
    have many (m : Nat) : c.row (m*d) (c.tap j)=c.row 0 (c.tap j) := by
      induction m with
      | zero => rw [Nat.zero_mul]
      | succ m ih => rw [Nat.succ_mul,Nat.add_comm,h,ih]
    have g := many (2^(j-r))
    rw [a,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (by omega : r≤j),
      ←Nat.zero_add (2^j*(2*u+1)),c.stride,decide_eq_true (by omega),Bool.xor_true] at g
    simp at g
  rintro ⟨m,rfl⟩ n
  rw [Nat.add_comm]
  exact c.periodic _ _ m _ (c.decreasing (Nat.lt_succ_self j))

variable (p : Program) (w : Word)

/-- The entire half-line including the endpoint. Positions z use
the clock's frame, before subtracting the mounting station. -/
def repeats (j d : Nat) :=
  ∀ t z, (carrier p w).tap j≤z →
    Ruler.frame (seed p w) (whenAt p w d+t) (z-(socket p w).station)=
    Ruler.frame (seed p w) t (z-(socket p w).station)

theorem tailPeriod (j d : Nat) : repeats p w j d ↔ 2^(j+1) ∣ d := by
  constructor
  · intro h
    apply (periodTap (carrier p w) j d).mp
    intro n
    rw [←real,←real,film,film,whenAt,Nat.mul_add]
    exact h (whenAt p w n) _ (Int.le_refl _)
  rintro ⟨m,rfl⟩ t z a
  rw [Ruler.add]
  apply Ruler.same (a:=z-(socket p w).station) _ t _ (Int.le_refl _)
  intro i b
  have l : (carrier p w).tap (j+1)<i+(socket p w).station :=
    Int.lt_of_lt_of_le ((carrier p w).decreasing (Nat.lt_succ_self j)) (by omega)
  have e := (carrier p w).periodic 0 _ m _ l
  rw [Nat.zero_add,←real,←real,film,film,Int.add_sub_cancel,
    show whenAt p w 0=0 by rw [whenAt,Nat.mul_zero],Ruler.origin] at e
  exact e

theorem singlePeriod (j d : Nat) :
    (∀ t, Ruler.frame (seed p w) (whenAt p w d+t) ((carrier p w).tap j-(socket p w).station)=
      Ruler.frame (seed p w) t ((carrier p w).tap j-(socket p w).station)) ↔
      repeats p w j d := by
  constructor
  · intro h
    rw [tailPeriod,←periodTap (carrier p w)]
    intro n
    rw [←real,←real,film,film,whenAt,Nat.mul_add]
    exact h (whenAt p w n)
  exact fun h t => h t _ (Int.le_refl _)

def fixedTail (j D : Nat) :=
  ∀ t z, (carrier p w).tap j≤z →
    Ruler.frame (seed p w) (D+t) (z-(socket p w).station)=
    Ruler.frame (seed p w) t (z-(socket p w).station)

def fixedTap (j D : Nat) :=
  ∀ t, Ruler.frame (seed p w) (D+t) ((carrier p w).tap j-(socket p w).station)=
    Ruler.frame (seed p w) t ((carrier p w).tap j-(socket p w).station)

theorem fullPeriod (j D : Nat) : fixedTap p w j D ↔ whenAt p w (2^(j+1)) ∣ D := by
  constructor
  · intro h
    let e := (socket p w).power
    have c : 2^e ∣ D := by
      by_cases z : D=0
      · rw [z];exact Nat.dvd_zero _
      let r := Gray.index (D-1)
      obtain ⟨u,f⟩ := Gray.boundary (D-1)
      have a : D=2^r*(2*u+1) := (Nat.sub_add_cancel (by omega : 1≤D)).symm.trans f
      by_cases b : e≤r
      · rw [a]
        exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 b) _
      have many (m : Nat) : fixedTap p w j (m*D) := by
        intro t
        induction m with
        | zero => rw [Nat.zero_mul,Nat.zero_add]
        | succ m ih => rw [Nat.succ_mul,Nat.add_comm _ D,Nat.add_assoc,h,ih]
      have g := many (2^(e-r))
      rw [a,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (by omega : r≤e)] at g
      have x := (tailPeriod p w j (2*u+1)).mp ((singlePeriod p w j _).mp g)
      have v : 2 ∣ 2*u+1 := Nat.dvd_trans (by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _) x
      omega
    obtain ⟨u,a⟩ := c
    rw [a] at h ⊢
    have x := (tailPeriod p w j u).mp ((singlePeriod p w j _).mp h)
    exact Nat.mul_dvd_mul_left _ x
  rintro ⟨n,rfl⟩
  rw [whenAt,Nat.mul_assoc]
  exact (singlePeriod p w j _).mpr ((tailPeriod p w j _).mpr (Nat.dvd_mul_right _ n))

theorem ordinary (j D : Nat) : fixedTail p w j D ↔ fixedTap p w j D := by
  constructor
  · exact fun h t => h t _ (Int.le_refl _)
  intro h
  obtain ⟨n,rfl⟩ := (fullPeriod p w j D).mp h
  rw [whenAt,Nat.mul_assoc]
  exact (tailPeriod p w j _).mpr (Nat.dvd_mul_right _ n)

end Rule30.Copper.GuardSentinel
