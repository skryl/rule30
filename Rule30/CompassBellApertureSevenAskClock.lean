import Rule30.CompassBellApertureSevenAskCode
import Rule30.CompassBellApertureSevenQuay

/-!
Every initial command record is a literal 45-bit word. A zero
installs all zeros. A one installs ones at 2, 15 and 17. The
source need never know the evolving data bit to lay them out.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ask

def pattern (a : Bool) (j : Nat) := a && decide (j=2 ∨ j=15 ∨ j=17)

def raw : List Bool → Nat → Bool
  | [],_ => false
  | a::xs,i => if i<45 then pattern a i else raw xs (i-45)

theorem beginning (a : Bool) (xs : List Bool) {i : Nat} (h : i<45) :
    drive (blocks (a::xs)) i=drive (packet a) i := by
  cases a <;> simp only [blocks,List.flatMap_cons,packet,Bool.false_eq_true,if_false,
    if_true,List.cons_append,List.nil_append,drive,size,
    show i-15-15<15 by omega,show i-30<15 by omega]

theorem tail (a : Bool) (xs : List Bool) (i : Nat) :
    drive (blocks (a::xs)) (45+i)=drive (blocks xs) i := by
  cases a <;> simp only [blocks,List.flatMap_cons,packet,Bool.false_eq_true,if_false,
    if_true,List.cons_append,List.nil_append,drive,size,
    show ¬45+i<15 by omega,show ¬45+i<30 by omega,show ¬45+i-15<15 by omega,
    show ¬45+i-15-15<15 by omega,show ¬45+i-30<15 by omega,
    show 45+i-15-15-15=i by omega,show 45+i-30-15=i by omega]

theorem valid (xs : List Bool) (i : Nat) :
    (raw xs i ^^ Harbor.clock i)=drive (blocks xs) i := by
  induction xs generalizing i with
  | nil => simp [raw,blocks,drive]
  | cons a xs ih =>
    by_cases u : i<45
    · have e : ∀ j : Fin 45,(pattern a j.val ^^ Harbor.clock j.val)=drive (packet a) j.val := by
        cases a <;> decide +kernel
      rw [raw,if_pos u,beginning a xs u]
      exact e ⟨i,u⟩
    obtain ⟨j,rfl⟩ : ∃ j,i=45+j := ⟨i-45,by omega⟩
    rw [tail,raw,if_neg u,Nat.add_sub_cancel_left,←ih,Harbor.clock,Harbor.clock,
      show (45+j)%15=j%15 by omega]

theorem rawEnd (xs : List Bool) (i : Nat) (u : 45*xs.length≤i) : raw xs i=false := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Nat.mul_succ] at u
    rw [raw,if_neg (by omega)]
    exact ih _ (by omega)

def flags (xs : List Bool) (i : Nat) := if i<4 then false else raw xs (i-4)

def driver : Quay.Driver where
  fill _ := false
  issue t a := a ^^ Harbor.clock (t.val+1+11)

theorem issued (xs : List Bool) (t : Nat) :
    driver.issue (Quay.phase t) (flags xs (t+1))=clock (blocks xs) (t+1) := by
  rw [clock,flags]
  split
  · rename_i h
    have z : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases z with rfl|rfl|rfl <;> decide +kernel
  rw [←valid]
  simp only [driver,Quay.phase,Harbor.clock,
    show (15+t%15+1+11)%15=(t+1-4)%15 by omega]

def track (xs : List Bool) : Quay.Track driver where
  pulse := clock (blocks xs)
  width := width xs
  positive := by unfold width;omega
  flags := flags xs
  shift := by
    intro i u
    unfold width at u
    change false=flags xs (i+1)
    rw [flags,if_neg (by omega),rawEnd xs _ (by omega)]
  issue := issued xs

theorem literal (xs : List Bool) {n : Nat} {a : Bool} (h : xs[n]?=some a)
    {j : Nat} (u : j<45) :
    (track xs).flags (4+45*n+j)=pattern a j := by
  change flags xs _=_
  rw [flags,if_neg (by omega),show 4+45*n+j-4=45*n+j by omega]
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have v : y=a := Option.some.inj h
      rw [v,Nat.mul_zero,Nat.zero_add,raw,if_pos u]
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [Nat.mul_succ,raw,if_neg (by omega),show 45*n+45+j-45=45*n+j by omega]
      exact ih ys h

end Rule30.Watched.Control.Seven.Edge.Ask
