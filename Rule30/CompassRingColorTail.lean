import Rule30.CompassRingColorBlock
import Rule30.CompassTriadFinite

/-!
After the two records of the empty suffix, the clock doubles at
each record. A finite receiver can therefore check the entire
infinite tail by a finite test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
open Queue.Filter (Machine)
open Queue (someUpTo anyBound)

structure Count (S : Type) where
  size : Nat
  index : S → Nat
  below : ∀ v, index v<size
  distinct : ∀ v w, index v=index w → v=w

namespace Count
variable {S T : Type}

def fin (k : Nat) : Count (Fin k) := ⟨k,Fin.val,Fin.isLt,fun _ _ => Fin.ext⟩

def bit : Count Bool := ⟨2,Bool.toNat,by decide,by decide⟩

def extra (a : Count S) : Count (Option S) where
  size := a.size+1
  index v := match v with | none => a.size | some u => a.index u
  below v := by
    cases v with
    | none => exact Nat.lt_succ_self _
    | some u => exact Nat.lt_succ_of_lt (a.below u)
  distinct v w := by
    cases v <;> cases w <;> dsimp
    · exact fun _ => rfl
    · next y => exact fun h => False.elim (Nat.ne_of_lt (a.below y) h.symm)
    · next x => exact fun h => False.elim (Nat.ne_of_lt (a.below x) h)
    exact fun h => congrArg some (a.distinct _ _ h)

def pair (a : Count S) (b : Count T) : Count (S × T) where
  size := a.size*b.size
  index v := a.index v.1 + a.size*b.index v.2
  below v := by
    have h := Nat.mul_le_mul_left a.size (b.below v.2)
    rw [Nat.mul_succ] at h
    have := a.below v.1
    omega
  distinct v w := by
    intro h
    have left := a.below v.1
    have right := a.below w.1
    have e : b.index v.2=b.index w.2 := by
      rcases Nat.lt_trichotomy (b.index v.2) (b.index w.2) with z|z|z
      · have t := Nat.mul_le_mul_left a.size z
        rw [Nat.mul_succ] at t
        omega
      · exact z
      have t := Nat.mul_le_mul_left a.size z
      rw [Nat.mul_succ] at t
      omega
    rw [e] at h
    exact Prod.ext (a.distinct _ _ (by omega)) (b.distinct _ _ e)

end Count

variable {S : Type} (m : Machine S Nat)

abbrev Hue := Fin 13
def reduce (n : Nat) : Hue := ⟨n%13,Nat.mod_lt _ (by decide)⟩
def twice (z : Hue × Option S) := (reduce (z.1.val*2),shift m z.2 z.1.val)

theorem dyadic (k : Nat) : gap (2^k)=2^k := by
  have e : level (2^k)=k := by
    apply Gray.selected (m:=0)
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
    simp
  rw [gap,e]

theorem advance (k : Nat) (v : Option S) (n : Nat) :
    trace m (2^k) v n=(iterateSource (twice m) (reduce (2^k),v) n).2 := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih =>
    rw [trace,dyadic,←Nat.mul_two,←Nat.pow_succ,iterateSource,ih]
    rw [twice]
    dsimp
    rw [show reduce ((reduce (2^k)).val*2)=reduce (2^(k+1)) by
      apply Fin.ext;rw [Nat.pow_succ];dsimp [reduce];omega]
    rfl

theorem tail (j : Nat) (v : Option S) :
    raises m (launch j []) v ↔ raises m (scale (j+1)) (m.read v [0,scale j%13]) := by
  have a : gap 13=1 := by
    have e : level 13=0 := Gray.selected (m:=6) (by decide)
    rw [gap,e]
  have b : gap 14=2 := by
    have e : level 14=1 := Gray.selected (m:=3) (by decide)
    rw [gap,e]
  rw [tip,tick,factorScale j (by decide),a,←Nat.mul_add,
    show scale j*13%13=0 by omega]
  change raises m (scale j*14) _ ↔ _
  rw [tick,factorScale j (by decide),b,←Nat.mul_add,stepScale,
    show scale j*14%13=scale j%13 by omega]
  rfl

def checkTail (count : Count S) (j : Nat) (v : Option S) :=
  let x := (reduce (scale (j+1)),m.read v [0,scale j%13])
  someUpTo (13*(count.size+1)) fun n => (iterateSource (twice m) x n).2.isNone

theorem checked (count : Count S) (j : Nat) (v : Option S) :
    checkTail m count j v=true ↔ raises m (launch j []) v := by
  rw [tail,raises]
  simp only [checkTail,anyBound,Option.isNone_iff_eq_none,scale,advance]
  let x := (reduce (scale (j+1)),m.read v [0,scale j%13])
  let c := (Count.fin 13).pair count.extra
  constructor
  · rintro ⟨n,_,h⟩
    exact ⟨n,h⟩
  rintro ⟨n,h⟩
  apply Classical.byContradiction
  intro z
  have good (i : Nat) (b : i<c.size) : (iterateSource (twice m) x i).2≠none :=
    fun bad => z ⟨i,Nat.le_of_lt b,bad⟩
  exact Triad.finiteTest c.index c.size c.below c.distinct (fun y => y.2≠none) good n h

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
