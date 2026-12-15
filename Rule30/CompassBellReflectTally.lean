import Rule30.CompassBellReflectTape

/-!
A literal transducer for the two comparison lengths. Start with
an empty first track and a single mark on the second. A separator
swaps the tracks. Every token writes one extra mark on the second
track. In particular the total size depends only on the number of
tokens. Neither update compares the amounts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

abbrev Amounts := Nat × Nat
def count (p : Amounts) (b : Bool) :=
  if b then (p.1,p.2+1) else (p.2,p.1+1)

def tally (xs : Bits) := xs.foldl count (0,1)
def total (p : Amounts) := p.1+p.2
def delta (p : Amounts) : Int := (p.1:Int)-p.2

theorem fold_total (xs : Bits) (p : Amounts) :
    total (xs.foldl count p)=total p+xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    cases b <;> simp [total,count] <;> omega

theorem fold_signed (xs : Bits) (p : Amounts) :
    delta (xs.foldl count p)=xs.foldl put (delta p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    have e : delta (count p b)=put (delta p) b := by
      cases b <;> simp [delta,count,put] <;> omega
    rw [List.foldl_cons,ih,e,List.foldl_cons]

theorem amount (xs : Bits) : total (tally xs)=xs.length+1 := by
  rw [tally,fold_total,Nat.add_comm]
  rfl

theorem difference (xs : Bits) : delta (tally xs)=rank xs := by
  rw [tally,fold_signed,show delta (0,1)= -1 by decide]
  rfl

theorem bound (xs : Bits) : (rank xs).natAbs≤xs.length+1 := by
  have a := amount xs
  rw [←difference]
  unfold total at a
  unfold delta
  omega

theorem unequal {w : Bits} (h : Shape w) :
    Reaches (start w) ↔ (tally (extract w)).1≠(tally (extract w)).2 := by
  rw [verdict h,←difference,delta]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
