import Rule30.QuickIslandsGroveBlocks

/-! A full generation takes one pass over the current tape,
including every data symbol. Starting with twice a power of
four stem units fixes the parity of the last stem. -/
namespace Rule30.Quick.Islands.Grove

def rounds : Nat → Nat → Nat → Nat
  | 0,r,m => r+m
  | d+1,r,m => 2^(d+1)*r+m+rounds d (3*r) m

def fourth : Nat → Nat
  | 0 => 0
  | d+1 => 9*fourth d+6

def input (d : Nat) (w : Data) := stem (2*2^(2*d))++flags w
def aligned (d m : Nat) := 10*rounds (2*d) 1 m
def ready (d m : Nat) := aligned d m+10*(5*fourth d+4+m)+5
def stock (d : Nat) := 9*fourth d+9

theorem odd (d : Nat) : 3*3^(2*d)=4*fourth d+3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ,Nat.pow_succ,Nat.pow_succ,fourth]
    omega

theorem generations (d r : Nat) (w : Data) :
    Safe (cfg 0 (stem (2*(2^d*r))++flags w)) (10*rounds d r w.length)
      (cfg 0 (stem (3*3^d*r)++flags w)) := by
  induction d generalizing r with
  | zero => simpa [rounds] using sweep r w
  | succ d ih =>
    have a := sweep (2^(d+1)*r) w
    have b := ih (3*r)
    have e : 3*(2^(d+1)*r)=2*(2^d*(3*r)) := by
      rw [Nat.pow_succ]
      ac_rfl
    have z : 3*3^(d+1)*r=3*3^d*(3*r) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [e] at a
    rw [rounds,Nat.mul_add,z]
    exact a.trans b

theorem copied (d : Nat) (w : Data) :
    Safe (cfg 0 (input d w)) (aligned d w.length)
      (cfg 0 (stem (4*fourth d+3)++flags w)) := by
  have a := generations (2*d) 1 w
  rw [Nat.mul_one,Nat.mul_one,odd] at a
  exact a

theorem unlock (a : Nat) (w : Data) :
    Safe (cfg 0 (stem (4*a+3)++flags w)) (10*(5*a+4+w.length)+5)
      (cfg 5 (writes w++stem (9*a+9))) := by
  have h := consume 0 (.inl rfl) (2*a+1) (H++flags w)
  rw [List.append_assoc H] at h
  have s := shift (flags w++stem (3*(2*a+1)))
  rw [List.append_assoc (flags w),←plus,
    show 3*(2*a+1)+3=2*(3*a+3) by omega] at s
  have a1 := interpret w (stem (2*(3*a+3)))
  have a2 := consume 5 (.inr rfl) (3*a+3) (writes w)
  have p := ((h.trans s).trans a1).trans a2
  have e : stem (4*a+3)=stem (2*(2*a+1))++H := by
    rw [show 4*a+3=2*(2*a+1)+1 by omega,plus]
    rfl
  rw [e,List.append_assoc]
  rw [show 10*(2*a+1)+5+10*w.length+10*(3*a+3)=10*(5*a+4+w.length)+5 by omega,
    show 3*(3*a+3)=9*a+9 by omega] at p
  exact p

theorem setup (d : Nat) (w : Data) :
    Safe (CTS.initial machine (input d w)) (ready d w.length)
      (cfg 5 (writes w++stem (stock d))) := by
  rw [ready,show aligned d w.length+10*(5*fourth d+4+w.length)+5=
    aligned d w.length+(10*(5*fourth d+4+w.length)+5) by omega]
  exact (copied d w).trans (unlock _ _)

theorem cycle (p : Nat) (l : p=0 ∨ p=5) (n : Nat) (a : 2≤n) :
    Safe (cfg p (stem n)) 10 (cfg p (stem (n+1))) := by
  have h := grow p l (stem (n-2))
  rw [←plus,show n-2+3=n+1 by omega] at h
  rw [show H++H++stem (n-2)=stem n by
    rw [List.append_assoc,←stem,←stem,show (n-2).succ.succ=n by omega]] at h
  exact h

theorem keeps (p : Nat) (l : p=0 ∨ p=5) (n k : Nat) (a : 2≤n) :
    Safe (cfg p (stem n)) (10*k) (cfg p (stem (n+k))) := by
  induction k with
  | zero => exact Safe.refl _
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (cycle _ l _ (by omega))

end Rule30.Quick.Islands.Grove
