import Rule30.CompassQueueFlareRetryLaunch

/-! A single contiguous detector serves both marked trials.
Once the steering front has passed, all possible plate phases
exclude the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
open Center.Reverse (word short)
open Quick.Seven.Library.Steer (base)
open Fast (Top)

def alarm : Detector := ⟨292,
  [true,false,true,true,false,false,false,true,false,false,false,false,false],by decide⟩

theorem pattern : ∀ i : Fin 13,alarm.pattern.get i=(141:Nat).testBit i.val := by decide +kernel

theorem fires (x : Row) : alarm.fires x ↔ word x 292 13=141 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<13
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 292 13) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 141<2^13 by decide) p)]
  intro h i
  rw [pattern i,←h,Center.word_bit x _ (show i.val<13 from i.isLt)]
  rfl

theorem absent : ∀ r : Fin 137,¬∀ i : Fin 13,
    base (↑r.val+↑i.val)=(141:Nat).testBit i.val := by decide +kernel

theorem permanent {x : Row} {t : Nat} (h : Wind x t) (l : 3465≤t) : ¬alarm.fires x := by
  intro f
  let d : Int := 292-(↑(t/11:Nat)+25*↑(t%11:Nat))
  apply absent ⟨(d%137).toNat,by omega⟩
  intro i
  have q : x ↑(292+i.val:Nat)=(141:Nat).testBit i.val := by
    rw [Int.natCast_add]
    exact (f i).trans (pattern i)
  rw [h.2 _ (by omega),lane,if_pos (by omega)] at q
  change base (↑(d%137).toNat+↑i.val)=_
  unfold base at q ⊢
  rwa [show (↑(d%137).toNat+↑i.val:Int)%137=
    (↑(292+i.val:Nat)-(↑(t/11:Nat)+25*↑(t%11:Nat)):Int)%137 by unfold d;omega]

def seed (z : Nat) := 0x382aa71fca8c2 ||| z<<<52

theorem beginTop (z : Nat) : Top (put z) (-10) (seed z) := by
  intro i
  rw [seed,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : i<52
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false]
    have g : ∀ i : Fin 52,put 0 (-10+↑i.val)=(0x382aa71fca8c2:Nat).testBit i.val :=
      by decide +kernel
    rw [←g ⟨i,h⟩]
    simp only [put,if_pos (show -10+(↑i:Int)<42 by omega)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x382aa71fca8c2<2^52)
    (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,decide_eq_true (by omega),
    Bool.true_and,put,if_neg (by omega),if_neg (by omega),show (-10+↑i-(42:Int)).toNat=i-52 by omega]

theorem nextTop {x : Row} {z t : Nat} (g : Wind x t) (h : Top x (-10) z) :
    Top (Rule30.step x) (-10) (Watched.tick (edge t) z) := by
  intro i
  cases i with
  | zero =>
    rw [Rule30.step,Watched.tick_zero]
    change localRule (x (-11)) (x (-10+↑(0:Nat))) (x (-10+↑(1:Nat)))=_
    rw [g.1,h 0,h 1]
  | succ i =>
    rw [Rule30.step,Watched.tick_next,show (-10:Int)+↑(i+1:Nat)-1= -10+↑i by omega,
      show (-10:Int)+↑(i+1:Nat)+1= -10+↑(i+2:Nat) by omega,h i,h (i+1),h (i+2)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
