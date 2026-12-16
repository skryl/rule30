import Rule30.FlarePinCopy

/-! A single-cell intervention at the appointment reverses the
stationary detector without modifying any cell of the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a : Int} {b : Bool} {t u n m k : Nat}

open DoubleRelay.Bobbin.Track

theorem lower (w : Port x a) (f : Fits t a) (l : 160<a) :
    ∃m,Armed x (site m) := by
  let d := (8*t)%11
  have p : site d+3<a-9 := by unfold d site;omega
  have q (i : Int) (g : i<a-9) : x i=bit (47+(i-site d)) := by
    rw [w.1 _ g]
    exact same (by unfold d site Fits at *;omega)
  refine ⟨d,fun i g => q i (by omega),?_⟩
  rw [wrd,wrd,wrd,wrd,wrd,q _ (by omega),q _ (by omega),q _ (by omega),q _ (by omega),
      show site d-site d=0 by omega,show site d+1-site d=1 by omega,
      show site d+1+1-site d=2 by omega,show site d+1+1+1-site d=3 by omega]
  decide

theorem listen (w : Port x a) (f : Fits t a) (l : 160<a) : Column.detects x ↔ x a=true := by
  obtain ⟨m,q⟩ := lower w f l
  rw [Column.equivalence q]
  let n := ((a-15)/13).toNat
  have d : pos n=a := f.position
  cases e : x a
  · exact iff_of_false (quiet (n:=n) (by rwa [d]) (by rwa [d])) (by decide)
  exact iff_of_true (sent (n:=n) (x:=x) (by rwa [d]) (by rwa [d])).rings rfl

theorem change (w : Port (run x t) a) : Port (Quiet.Beam.veto x t a) a := by
  constructor
  · intro i l
    rw [Quiet.Beam.veto,if_neg (by omega),w.1 _ l]
  rw [←w.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<9
  · rw [word_bit _ _ z,word_bit _ _ z,Quiet.Beam.veto,if_neg (by omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r)]

theorem flipped (x : Row) (t : Nat) (i : Int) :
    Column.detects (Quiet.Beam.veto (connect x t i) t (place t)) ↔
      ¬Column.detects (connect x t i) := by
  rw [listen (change (cover ..)) (ready _) (by unfold place;omega),
      Quiet.Beam.veto,if_pos rfl,alarm (ready _) (cover ..)]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
