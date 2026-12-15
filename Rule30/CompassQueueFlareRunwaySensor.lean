import Rule30.CompassQueueFlareRunway

/-! One contiguous detector and the permanent exclusion time
on the standard steering plate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Center.Reverse (word short)
open Quick.Seven.Library.Steer (base)
open Fast (Top)

def alarm : Detector := ⟨2578,[true,false,true,false,false,false,true,true,
  true,false,false,true,true,true,false,false],by decide⟩

theorem pattern : ∀ i : Fin 16,alarm.pattern.get i=(14789:Nat).testBit i.val :=
  by decide +kernel

theorem fires (x : Row) : alarm.fires x ↔ word x 2578 16=14789 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<16
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 16≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 2578 16) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 14789<2^16 by decide) p)]
  intro h i
  rw [pattern i,←h,Center.word_bit x _ (show i.val<16 from i.isLt)]
  rfl

theorem active {x : Row} {z : Nat} (h : Top x (-10) z) :
    alarm.fires x ↔ seen z=true := by
  rw [fires,show (2578:Int)= -10+↑(2588:Nat) by decide,
      Rounds.packed (h.higher 2588),seen,beq_iff_eq]

theorem absent : ∀ r : Fin 137,¬∀ i : Fin 16,
    base (↑r.val+↑i.val)=(14789:Nat).testBit i.val := by decide +kernel

theorem permanent {x : Row} {t : Nat} (h : Wind x t) (l : 28644≤t) : ¬alarm.fires x := by
  intro f
  let v : Int := 2578-(↑(t/11:Nat)+25*↑(t%11:Nat))
  apply absent ⟨(v%137).toNat,by omega⟩
  intro i
  have q : x ↑(2578+i.val:Nat)=(14789:Nat).testBit i.val := by
    rw [Int.natCast_add]
    exact (f i).trans (pattern i)
  rw [h.2 _ (by omega),lane,if_pos (by omega)] at q
  change base (↑(v%137).toNat+↑i.val)=_
  unfold base at q ⊢
  rwa [show (↑(v%137).toNat+↑i.val:Int)%137=
    (↑(2578+i.val:Nat)-(↑(t/11:Nat)+25*↑(t%11:Nat)):Int)%137 by unfold v;omega]

theorem strides (z t : Nat) : stride z t=Watched.tick (edge t) z := by
  have h : ∀ i : Fin 137,
      ((0x10d3c3af24b8e514b2db6d353ac568b59ad:Nat) >>> i.val)%2=(edge i.val).toNat :=
    by decide +kernel
  have e : edge (t%137)=edge t := by unfold edge base;congr 2;omega
  have g := h ⟨t%137,by omega⟩
  rw [stride,Watched.tick,←e]
  exact congrArg (fun i => ((z<<<1) ||| i) ^^^ (z ||| (z>>>1))) g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
