import Rule30.TrackFugueFlow

/-! At each variable letter the X one-rail lies on the same
diagonal as the Y middle-record contact. These six contacts per
tile alternate indefinitely. Both choices of each tile are legal
ordinary inputs. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def track (n i : Nat) := base n 0+↑(pin i 159)
def pulse (x : Row) (s : Int) (t : Nat) := run x t (s+t)

theorem aligned (i : Fin 8) (l : i.val%4≠3) :
    (Xsites i.val)[1]?=some (pin i.val 159) ∧
    (Ysites i.val)[10]?=some (pin i.val 159) ∧
    pin i.val 159<1816 := by
  exact (show ∀i : Fin 8,i.val%4≠3 →
    (Xsites i.val)[1]?=some (pin i.val 159) ∧ (Ysites i.val)[10]?=some (pin i.val 159) ∧
    pin i.val 159<1816 by decide +kernel) i l

theorem alive (u v : Word) (a : Bool) (k : Nat) (i : Fin 8) (l : i.val%4≠3) :
    let s := track u.length i.val
    let p := pulse (row u v a) s
    let b := digit (hot a k) i.val
    p (clock k)=b ∧ p (clock k+145)=b ∧ p (clock (k+1))=(!b) := by
  have h (j : Nat) :
      pulse (row u v a) (track u.length i.val) (clock k+j)=
      (frame a (phase k+j)).testBit (pin i.val 159) := by
    rw [pulse,show track u.length i.val+↑(clock k+j:Nat)=
      base u.length (clock k+j)+↑(pin i.val 159) by unfold track base;omega]
    exact ((during u v a k j) _ (Nat.lt_trans (aligned i l).2.2 (by decide))).symm
  dsimp only
  rw [show clock (k+1)=clock k+954 by unfold clock;omega,h 954,h 145,←Nat.add_zero (clock k),h 0]
  clear h
  unfold phase hot
  by_cases g : k%2=0 <;> simp only [g,↓reduceIte] <;> cases a <;>
    revert l <;> revert i <;> decide +kernel

theorem distinct (u v : Word) (k : Nat) (i : Fin 8) (l : i.val%4≠3) :
    let s := track u.length i.val
    let p := pulse (row u v false) s
    let q := pulse (row u v true) s
    p (clock k)≠q (clock k) ∧ p (clock k+145)≠q (clock k+145) ∧
    p (clock (k+1))≠q (clock (k+1)) := by
  have a := alive u v false k i l
  have b := alive u v true k i l
  dsimp only at a b ⊢
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  unfold hot
  by_cases g : k%2=0 <;> simp only [g,↓reduceIte] <;> clear a b <;>
    revert l <;> revert i <;> decide +kernel

theorem persists (x : Row) (s : Int) (t d : Nat) :
    run (alter (run x t) (s+t)) d (s+↑(t+d:Nat))≠pulse x s (t+d) := by
  rw [pulse,run_add,Int.natCast_add,←Int.add_assoc]
  exact (east_of _ _ _).1

end Rule30.TrackFugue
