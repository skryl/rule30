import Rule30.TrackSpoolLineRead

/-! Causality at every generated boundary. An intervention on the last
candidate X1 contact of the first bank determines every future complete
configuration under one unchanged schedule. The edited instant itself
need not decode to a valid tape. -/
namespace Rule30.TrackSpool.Line
open DoubleRelay.Bobbin
set_option Elab.async false

def patch (z : Int) (d j : Nat) (b a : Bool) :=
  Front.pulse z (index d j false) (Front.row z b (index d j false)) a
def replay (z : Int) (d j : Nat) (b a : Bool) (k : Nat) (y : Bool) :=
  run (patch z d j b a) (clock d k y-clock d j false)

variable {d j k : Nat} {z : Int} {a b y : Bool}

theorem grows (d : Nat) (h : j<k) : scale d j*2≤scale d k := by
  rw [scale,scale]
  split
  · split
    · exact Depth.scale _ h
    rw [←Depth.twice]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [if_neg (by omega)]
  exact Depth.scale _ h

theorem increasing (d k : Nat) :
    clock d k false<clock d k true ∧ clock d k true<clock d (k+1) false := by
  have p := (sizes d k).1
  have g := grows d (show k<k+1 by omega)
  constructor
  · exact Depth.strictly (Depth.timing p).1
  apply Depth.strictly
  simp only [index,Depth.boundary,Bool.false_eq_true,↓reduceIte]
  omega

theorem later (d : Nat) (h : Depth.Future j k y) :
    index d j false<low (scale d k) y ∧ low (scale d k) y≤index d k y := by
  have p := (sizes d j).1
  have q := (sizes d k).1
  rcases h with u|⟨rfl,rfl⟩
  · have g := grows d u
    cases y <;> simp only [index,Depth.boundary,low,Bool.false_eq_true,↓reduceIte] <;> omega
  simp only [index,Depth.boundary,low,Bool.false_eq_true,↓reduceIte]
  omega

theorem after (d : Nat) (h : Depth.Future j k y) : index d j false<index d k y :=
  Nat.lt_of_lt_of_le (later d h).1 (later d h).2

theorem contact (z : Int) (d j : Nat) (b a : Bool) :
    patch z d j b a=
      Window.setAt (run (Front.initial z b) (clock d j false))
        (Depth.bright z (scale d j) false (scale d j-1) 1) a := by
  rw [Depth.inputSite (sizes d j).1];rfl

theorem change (h : Depth.Future j k y) :
    Field (replay z d j b a k y) z (scale d k) y a := by
  have g := Depth.later (Depth.set (Depth.installed z _ b) a) (Nat.le_of_lt (after d h))
  exact ⟨g.1.1,fun i p q => g.2 i (Nat.lt_of_lt_of_le (later d h).1 p) q⟩

theorem causal (z : Int) (d : Nat) (b a : Bool) (h : Depth.Future j k y) :
    read (replay z d j b a k y) z d k y=
      iterateSource CTS.next (source d a) (Code.elapsed (source d a) (2*k+y.toNat)) := by
  rw [Code.source];exact picture (change h)

theorem same (z : Int) (d j : Nat) (b : Bool) :
    patch z d j b b=run (Front.initial z b) (clock d j false) := by
  funext i
  rw [patch,Front.pulse,Window.setAt]
  split
  · rename_i e
    rw [e]
    exact (Front.copies _ _ (Nat.le_refl _)).1.symm
  rfl

theorem restored (z : Int) (d : Nat) (b : Bool) (h : Depth.Future j k y) :
    replay z d j b b k y=run (Front.initial z b) (clock d k y) := by
  have e : clock d j false<clock d k y := Depth.strictly (after d h)
  rw [replay,same,←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)]

end Rule30.TrackSpool.Line
