import Rule30.WatchHeadCanalHarborProof

/-! A unique spatial stamp followed by one data cell.
The two detector words differ in just that one cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Center.Reverse (word short)
open Fast (Top)
open Flare.Retry

def stamp : Detector := ⟨328,
  [false,true,false,true,true,false,true,false,true,false,true,false],by decide⟩

def reply (r : Bool) : Detector := ⟨328,
  [false,true,false,true,true,false,true,false,true,false,true,false,r],by cases r <;> decide⟩

theorem pattern : ∀ i : Fin 12,stamp.pattern.get i=(1370:Nat).testBit i.val := by decide +kernel
theorem pattern13 (r : Bool) : ∀ i : Fin 13,
    (reply r).pattern.get i=(1370+4096*r.toNat).testBit i.val := by
  cases r <;> decide +kernel

theorem fires (x : Row) : stamp.fires x ↔ Center.Reverse.word x 328 12=1370 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<12
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 328 12) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1370<2^12 by decide) p)]
  intro h i
  rw [pattern i,←h,Center.word_bit x _ (show i.val<12 from i.isLt)]
  rfl

theorem positive (r : Bool) (x : Row) : (reply r).fires x ↔ Center.Reverse.word x 328 13=(1370+4096*r.toNat) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<13
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern13 r ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 328 13) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (1370+4096*r.toNat)<2^13 by cases r <;> decide) p)]
  intro h i
  rw [pattern13 r i,←h,Center.word_bit x _ (show i.val<13 from i.isLt)]
  rfl

theorem signature {x : Row} {r : Bool} (h : (reply r).fires x) : stamp.fires x := by
  intro i
  exact (h ⟨i.val,by change i.val<13;have g : i.val<12 := i.isLt;omega⟩).trans
    ((show ∀ i : Fin 12,(reply r).pattern.get ⟨i.val,by change i.val<13;omega⟩=stamp.pattern.get i
       by cases r <;> decide +kernel) i)

theorem token {x : Row} {r : Bool} (h : (reply r).fires x) :
    x 340=r ∧ Rule30.step x 339=(!r) := by
  have a : x 338=true := h ⟨10,by change 10<13;decide⟩
  have b : x 339=false := h ⟨11,by change 11<13;decide⟩
  have d : x 340=r := h ⟨12,by change 12<13;decide⟩
  refine ⟨d,?_⟩
  change localRule (x 338) (x 339) (x 340)=_
  rw [a,b,d]
  cases r <;> rfl

theorem absent : ∀ r : Fin 137,¬∀ i : Fin 12,
    Quick.Seven.Library.Steer.base (↑r.val+↑i.val)=(1370:Nat).testBit i.val := by decide +kernel

theorem permanent {x : Row} {t : Nat} (h : Anchor.Wind x t) (l : 3850≤t) : ¬stamp.fires x := by
  intro f
  let d : Int := 328-(↑(t/11:Nat)+25*↑(t%11:Nat))
  apply absent ⟨(d%137).toNat,by omega⟩
  intro i
  have q : x ↑(328+i.val:Nat)=(1370:Nat).testBit i.val := by
    rw [Int.natCast_add]
    exact (f i).trans (pattern i)
  rw [h.2 _ (by omega),Anchor.lane,if_pos (by omega)] at q
  change Quick.Seven.Library.Steer.base (↑(d%137).toNat+↑i.val)=_
  unfold Quick.Seven.Library.Steer.base at q ⊢
  rwa [show (↑(d%137).toNat+↑i.val:Int)%137=
    (↑(328+i.val:Nat)-(↑(t/11:Nat)+25*↑(t%11:Nat)):Int)%137 by unfold d;omega]

namespace Trial
variable (c : Trial)

theorem signal (g : c.Verified) (t : Nat) :
    if t=3380 then (reply c.answer).fires (c.history t)
    else ¬stamp.fires (c.history t) := by
  by_cases l : t<3850
  · obtain ⟨y,p,u⟩ := c.through (k:=3850) (d:=0) c.beginTop g t (Nat.zero_le _) l
    rw [good] at u
    split
    · rename_i e
      rw [if_pos (beq_iff_eq.mpr e),beq_iff_eq] at u
      rw [positive,show (328:Int)= -10+↑(338:Nat) by decide,Flare.Rounds.packed (p.higher 338)]
      exact u
    rename_i e
    rw [if_neg (mt beq_iff_eq.mp e)] at u
    rw [fires,show (328:Int)= -10+↑(338:Nat) by decide,Flare.Rounds.packed (p.higher 338)]
    exact bne_iff_ne.mp u
  rw [if_neg (by omega)]
  exact permanent (c.wind t) (by omega)

theorem unique (g : c.Verified) (t : Nat) : stamp.fires (c.history t) ↔ t=3380 := by
  have h := c.signal g t
  split at h
  · rename_i e
    exact iff_of_true (signature h) e
  rename_i e
  exact iff_of_false h e

theorem reports (g : c.Verified) (r : Bool) (t : Nat) :
    (reply r).fires (c.history t) ↔ t=3380 ∧ r=c.answer := by
  have h := c.signal g 3380
  rw [if_pos rfl] at h
  constructor
  · intro p
    have e := (c.unique g t).mp (signature p)
    subst t
    exact ⟨rfl,(token p).1.symm.trans (token h).1⟩
  rintro ⟨rfl,rfl⟩
  exact h

theorem westbound (g : c.Verified) :
    c.history 3380 340=c.answer ∧ c.history 3381 339=(!c.answer) := by
  have h := token ((c.reports g c.answer 3380).mpr ⟨rfl,rfl⟩)
  refine ⟨h.1,?_⟩
  rw [show 3381=3380+1 by decide,history,c.idle (by omega)]
  exact h.2

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
