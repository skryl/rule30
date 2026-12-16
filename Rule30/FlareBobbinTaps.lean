import Rule30.FlareBobbinRun

/-! At a genuine FIFO visit, two calibrated moving cells distinguish every empty queue from every nonempty one, regardless of the write position. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {c : Clock} {s y : Memory} {k i j t n : Nat}

theorem bitLift (c : Clock) {m : Nat} (f : n%2^j=m%2^j)
    (g : c.row n (c.tap j)=c.row m (c.tap j)) :
    n%2^(j+1)=m%2^(j+1) := by
  have h (a b : Nat) (l : a≤b) (d : a%2^j=b%2^j)
      (w : c.row a (c.tap j)=c.row b (c.tap j)) :
      a%2^(j+1)=b%2^(j+1) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le l
    have u : 2^j ∣ x := (c.period a x j).mp ((c.residue ..).mpr d.symm)
    obtain ⟨y,rfl⟩ := u
    by_cases p : y%2=1
    · rw [c.stride,decide_eq_true p,Bool.xor_true] at w
      exact False.elim ((Bool.not_eq_self _).mp w.symm)
    obtain ⟨z,rfl⟩ : ∃ z,y=2*z := ⟨y/2,by omega⟩
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.add_mul_mod_self_left]
  rcases Nat.le_total n m with l|l
  · exact h n m l f g
  exact (h m n l f.symm g.symm).symm

theorem cells (c : Clock) {m : Nat} (l : n%2^j=m%2^j) :
    (c.row n (c.tap j)=c.row m (c.tap j) ∧
      c.row n (c.tap (j+1))=c.row m (c.tap (j+1))) ↔
      n%2^(j+2)=m%2^(j+2) := by
  constructor
  · exact fun p => bitLift c (bitLift c l p.1) p.2
  intro h
  have g := (c.band ..).mp ((c.residue ..).mpr h)
  exact ⟨g _ (c.decreasing (by omega)) (by unfold Clock.tap;omega),
    g _ (c.decreasing (by omega)) (by unfold Clock.tap;omega)⟩

def origin (k : Nat) := 2^(3*k)*5
def reference (c : Clock) (k : Nat) :=
  c.row (c.offset (origin k) (3*k+3))

def EmptyPair (c : Clock) (x : Row) (k : Nat) :=
  x (c.tap (3*k+1))=reference c k (c.tap (3*k+1)) ∧
    x (c.tap (3*k+2))=reference c k (c.tap (3*k+2))

theorem lower (e : c.E+t=age k s) :
    t%2^(3*k+1)=c.offset (origin k) (3*k+3)%2^(3*k+1) := by
  have v : c.check (c.row t) (origin k) (3*k+1)=true := by
    rw [c.test,e,low,origin,Nat.pow_succ,Nat.mul_mod_mul_left]
    simp
  have g := (c.residue ..).mp v
  have z : c.offset (origin k) (3*k+1)%2^(3*k+1)=
      c.offset (origin k) (3*k+3)%2^(3*k+1) := by
    have f : c.check (c.row (c.offset (origin k) (3*k+3))) (origin k) (3*k+1)=true := by
      rw [c.test,c.offset_age,show 3*k+3=3*k+1+2 by omega,Nat.pow_add (m:=3*k+1),
        Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact ((c.residue ..).mp f).symm
  exact g.trans z

theorem emptyAt (e : c.E+t=age k s) : EmptyPair c (c.row t) k ↔ s.ones=[] := by
  rw [EmptyPair,reference,cells c (lower e)]
  have v := (c.residue t (c.offset (origin k) (3*k+3)) (3*k+3)).symm.trans
    (c.test t (origin k) (3*k+3))
  rw [v,e,age,origin,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
    ←emptyMod]
  constructor
  · intro p
    have w := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) p
    unfold size at w;omega
  intro p
  congr 1
  unfold size;omega

theorem twoCells (e : c.E=age 0 s) :
    drains s ↔ ∃ k, EmptyPair c (c.row (time s k)) k := by
  rw [draining]
  apply exists_congr
  exact fun k => (emptyAt (reached e k).1).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin
