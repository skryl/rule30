import Rule30.WatchHeadCanalConfluenceProof

/-! A unique spatial stamp followed by one data cell.
The two detector words differ in just that one cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
open Center.Reverse (word short)
open Fast (Top)
open Flare.Retry

def stamp : Detector := ⟨1119,
  [true,false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false],by decide⟩

def reply (r : Bool) : Detector := ⟨1119,
  [true,false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,r],by cases r <;> decide⟩

theorem pattern : ∀ i : Fin 30,stamp.pattern.get i=(359222509:Nat).testBit i.val := by decide +kernel
theorem pattern31 (r : Bool) : ∀ i : Fin 31,
    (reply r).pattern.get i=(359222509+1073741824*r.toNat).testBit i.val := by
  cases r <;> decide +kernel

theorem fires (x : Row) : stamp.fires x ↔ Center.Reverse.word x 1119 30=359222509 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<30
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 30≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 1119 30) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 359222509<2^30 by decide) p)]
  intro h i
  rw [pattern i,←h,Center.word_bit x _ (show i.val<30 from i.isLt)]
  rfl

theorem positive (r : Bool) (x : Row) : (reply r).fires x ↔ Center.Reverse.word x 1119 31=(359222509+1073741824*r.toNat) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<31
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern31 r ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 31≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 1119 31) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (359222509+1073741824*r.toNat)<2^31 by cases r <;> decide) p)]
  intro h i
  rw [pattern31 r i,←h,Center.word_bit x _ (show i.val<31 from i.isLt)]
  rfl

theorem signature {x : Row} {r : Bool} (h : (reply r).fires x) : stamp.fires x := by
  intro i
  exact (h ⟨i.val,by change i.val<31;have g : i.val<30 := i.isLt;omega⟩).trans
    ((show ∀ i : Fin 30,(reply r).pattern.get ⟨i.val,by change i.val<31;omega⟩=stamp.pattern.get i
       by cases r <;> decide +kernel) i)

theorem token {x : Row} {r : Bool} (h : (reply r).fires x) :
    x 1149=r ∧ Rule30.step x 1148=(!r) := by
  have a : x 1147=true := h ⟨28,by change 28<31;decide⟩
  have b : x 1148=false := h ⟨29,by change 29<31;decide⟩
  have d : x 1149=r := h ⟨30,by change 30<31;decide⟩
  refine ⟨d,?_⟩
  change localRule (x 1147) (x 1148) (x 1149)=_
  rw [a,b,d]
  cases r <;> rfl

theorem absent : ∀ r : Fin 137,¬∀ i : Fin 30,
    Quick.Seven.Library.Steer.base (↑r.val+↑i.val)=(359222509:Nat).testBit i.val := by decide +kernel

theorem permanent {x : Row} {t : Nat} (h : Anchor.Wind x t) (l : 12749≤t) : ¬stamp.fires x := by
  intro f
  let d : Int := 1119-(↑(t/11:Nat)+25*↑(t%11:Nat))
  apply absent ⟨(d%137).toNat,by omega⟩
  intro i
  have q : x ↑(1119+i.val:Nat)=(359222509:Nat).testBit i.val := by
    rw [Int.natCast_add]
    exact (f i).trans (pattern i)
  rw [h.2 _ (by omega),Anchor.lane,if_pos (by omega)] at q
  change Quick.Seven.Library.Steer.base (↑(d%137).toNat+↑i.val)=_
  unfold Quick.Seven.Library.Steer.base at q ⊢
  rwa [show (↑(d%137).toNat+↑i.val:Int)%137=
    (↑(1119+i.val:Nat)-(↑(t/11:Nat)+25*↑(t%11:Nat)):Int)%137 by unfold d;omega]

namespace Trial
variable (c : Trial)

theorem signal (g : c.Verified) (t : Nat) :
    if t=12279 then (reply c.answer).fires (c.history t)
    else ¬stamp.fires (c.history t) := by
  by_cases l : t<12749
  · obtain ⟨y,p,u⟩ := c.through (k:=12749) (d:=0) c.beginTop g t (Nat.zero_le _) l
    rw [good] at u
    split
    · rename_i e
      rw [if_pos (beq_iff_eq.mpr e),beq_iff_eq] at u
      rw [positive,show (1119:Int)= -10+↑(1129:Nat) by decide,Flare.Rounds.packed (p.higher 1129)]
      exact u
    rename_i e
    rw [if_neg (mt beq_iff_eq.mp e)] at u
    rw [fires,show (1119:Int)= -10+↑(1129:Nat) by decide,Flare.Rounds.packed (p.higher 1129)]
    exact bne_iff_ne.mp u
  rw [if_neg (by omega)]
  exact permanent (c.wind t) (by omega)

theorem unique (g : c.Verified) (t : Nat) : stamp.fires (c.history t) ↔ t=12279 := by
  have h := c.signal g t
  split at h
  · rename_i e
    exact iff_of_true (signature h) e
  rename_i e
  exact iff_of_false h e

theorem reports (g : c.Verified) (r : Bool) (t : Nat) :
    (reply r).fires (c.history t) ↔ t=12279 ∧ r=c.answer := by
  have h := c.signal g 12279
  rw [if_pos rfl] at h
  constructor
  · intro p
    have e := (c.unique g t).mp (signature p)
    subst t
    exact ⟨rfl,(token p).1.symm.trans (token h).1⟩
  rintro ⟨rfl,rfl⟩
  exact h

theorem westbound (g : c.Verified) :
    c.history 12279 1149=c.answer ∧ c.history 12280 1148=(!c.answer) := by
  have h := token ((c.reports g c.answer 12279).mpr ⟨rfl,rfl⟩)
  obtain ⟨_,e,f,_⟩ := c.order
  refine ⟨h.1,?_⟩
  rw [show 12280=12279+1 by decide,history,c.idle (by omega) (by omega)]
  exact h.2

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
