import Rule30.GridDelayOrderCut
import Rule30.CompassTriadFinite

/-!
Even if a reader knows both dimensions, an exact left-to-right
reader of the finite physical patch needs at least 2^n states.
The same bound holds on the original input words.
-/
namespace Rule30.Grid.DelayWord.Order
open Rotor.Front.Pair.Compass.Triad (numbers)

def bits : Nat → Nat → Word
  | 0, _ => []
  | n+1, i => decide (i%2=1)::bits n (i/2)

theorem length_bits (n i : Nat) : (bits n i).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [bits,List.length_cons,ih]

theorem weight (n i : Nat) (h : i<2^n) : pack (bits n i)=i := by
  induction n generalizing i with
  | zero => rw [bits,pack];omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [bits,pack,ih _ (by omega)]
    by_cases a : i%2=1 <;> simp [a] <;> omega

def source (n i : Nat) := changes false (bits n i)

theorem table (n i j : Nat) (l : i<2^n) (r : j<2^n) :
    (∃ t, run (row (source n i) (bits n j)) t (path t)=true) ↔ i≤j := by
  rw [detects _ _ (by simp [source,length_bits]),number,source,onto,weight n i l,weight n j r]

def interval (y : Row) (a : Int) (m : Nat) : Word :=
  (List.range m).map (fun i => y (a+↑i))

def blank (n : Nat) : Word := List.replicate n false

def westPart (n : Nat) (u : Word) :=
  interval (row (blank n) u) (-move n) (size n-depth n)
def eastPart (x : Word) :=
  interval (row x (blank x.length)) (cut x.length) (depth x.length+957)

/-- The finite physical patch between the two common exteriors,
in increasing order of sites. -/
def patch (x u : Word) :=
  interval (row x u) (-move x.length) (size x.length-depth x.length) ++
  interval (row x u) (cut x.length) (depth x.length+957)

theorem separate (x u : Word) : patch x u=westPart x.length u++eastPart x := by
  have h : x.length=(blank x.length).length := by simp [blank]
  have b := large x.length
  have e : depth x.length≤size x.length := by unfold depth size units;omega
  unfold patch westPart eastPart interval
  have pair {a b c d : Word} (l : a=c) (r : b=d) : a++b=c++d := by rw [l,r]
  apply pair
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [split x (blank x.length) u (blank x.length) h,
      if_pos (by unfold cut;omega)]
  apply List.map_congr_left
  intro i _
  rw [split x (blank x.length) u (blank x.length) h,if_neg (by omega)]

theorem lower_bound (n m : Nat) (save : Nat → Fin m) (read : Nat → Fin m → Prop)
    (ok : ∀ i j, i<2^n → j<2^n → (read i (save j) ↔ i≤j)) : 2^n≤m := by
  apply numbers (fun i => (save i).val) _ _ (fun _ _ => Fin.isLt _)
  intro i j l r eq
  have e : save i=save j := Fin.ext eq
  have a := (ok i i l l).mpr (Nat.le_refl _)
  have b := (ok j j r r).mpr (Nat.le_refl _)
  rw [e] at a
  rw [←e] at b
  exact Nat.le_antisymm ((ok i j l r).mp a) ((ok j i r l).mp b)

theorem physical (n m : Nat) (q : Fin m) (step : Fin m → Bool → Fin m)
    (done : Fin m → Prop)
    (ok : ∀ x u : Word, x.length=n → u.length=n →
      (done ((patch x u).foldl step q) ↔ ∃ t, run (row x u) t (path t)=true)) :
    2^n≤m := by
  apply lower_bound n m (fun j => (westPart n (bits n j)).foldl step q)
    (fun i state => done ((eastPart (source n i)).foldl step state))
  intro i j l r
  have h : (source n i).length=n := by simp [source,length_bits]
  have b := ok _ _ h (length_bits n j)
  rw [separate,h,List.foldl_append,table n i j l r] at b
  exact b

theorem input (n m : Nat) (q : Fin m) (step : Fin m → Bool → Fin m)
    (done : Fin m → Prop)
    (ok : ∀ x u : Word, x.length=n → u.length=n →
      (done ((x++u).foldl step q) ↔ ∃ t, run (row x u) t (path t)=true)) :
    2^n≤m := by
  let save (i : Nat) := (source n i).foldl step q
  have a (i j : Nat) (l : i<2^n) (r : j<2^n) :
      done ((bits n j).foldl step (save i)) ↔ i≤j := by
    have h : (source n i).length=n := by simp [source,length_bits]
    have b := ok _ _ h (length_bits n j)
    rw [List.foldl_append,table n i j l r] at b
    exact b
  apply numbers (fun i => (save i).val) _ _ (fun _ _ => Fin.isLt _)
  intro i j l r eq
  have e : save i=save j := Fin.ext eq
  have f := (a i i l l).mpr (Nat.le_refl _)
  have b := (a j j r r).mpr (Nat.le_refl _)
  rw [e] at f
  rw [←e] at b
  exact Nat.le_antisymm ((a i j l r).mp b) ((a j i r l).mp f)

theorem nonregular (m : Nat) (q : Fin m) (step : Fin m → Bool → Fin m)
    (done : Fin m → Prop) :
    ¬∀ x u : Word, x.length=u.length →
      (done ((patch x u).foldl step q) ↔ ∃ t, run (row x u) t (path t)=true) := by
  intro h
  have a := physical m m q step done (fun x u l r => h x u (l.trans r.symm))
  have b := large m
  have c := capacity m
  omega

end Rule30.Grid.DelayWord.Order
