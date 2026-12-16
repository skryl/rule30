import Rule30.CompassQueueFlareForkHistory

/-! At one fixed station, verify every tick up to the steering
plate and exclude every later match on that plate. Check the
three moving high cells in the same pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
open Fast (Top)
open Center.Reverse (word short)
open Quick.Seven.Library.Steer (base)
set_option Elab.async false

def alarm : Detector := ⟨266,
  [false,true,true,true,false,true,true,false,true,true,false,true],by decide⟩

private theorem pattern : ∀ i : Fin 12,alarm.pattern.get i=(0xb6e:Nat).testBit i.val :=
  by decide +kernel

theorem fires (x : Row) : alarm.fires x ↔ word x 266 12=0xb6e := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<12
    · rw [Center.word_bit _ _ g]
      exact (h ⟨i,g⟩).trans (pattern ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 266 12) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xb6e<2^12 by decide) p)]
  intro h i
  rw [pattern i,←h,Center.word_bit x _ (show i.val<12 from i.isLt)]
  rfl

private theorem absent : ∀ r : Fin 137,¬∀ i : Fin 12,
    base (↑r.val+↑i.val)=(0xb6e:Nat).testBit i.val := by decide +kernel

theorem permanent {x : Row} {t : Nat} (h : Retry.Anchor.Wind x t) (l : 3168≤t) : ¬alarm.fires x := by
  intro f
  let d : Int := 266-(↑(t/11:Nat)+25*↑(t%11:Nat))
  apply absent ⟨(d%137).toNat,by omega⟩
  intro i
  have q : x ↑(266+i.val:Nat)=(0xb6e:Nat).testBit i.val := by
    rw [Int.natCast_add]
    exact (f i).trans (pattern i)
  rw [h.2 _ (by omega),Retry.Anchor.lane,if_pos (by omega)] at q
  change base (↑(d%137).toNat+↑i.val)=_
  unfold base at q ⊢
  rwa [show (↑(d%137).toNat+↑i.val:Int)%137=
    (↑(266+i.val:Nat)-(↑(t/11:Nat)+25*↑(t%11:Nat)):Int)%137 by unfold d;omega]

def applyWord (z : Nat) : Option Nat → Nat
  | some j => z ^^^ 2^(j+10)
  | none => z

theorem stepWord {x : Row} {z : Nat} (h : Top x (-10) z) (u : Option Nat) :
    Top (applyAt x u) (-10) (applyWord z u) := by
  cases u with
  | none => exact h
  | some j =>
    intro i
    rw [applyAt,applyWord,Copy.flip,h i,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]

variable (b p q : Bool)

def expect (t : Nat) := b && ((!p && t==444) || (p==q && t==2627))
def moving (t z : Nat) :=
  if t==136 then z.testBit 212 == (b ^^ p)
  else if t==664 then z.testBit 736 == (b ^^ p ^^ q)
  else if t==2872 then z.testBit 2940 == (if b then p==q else p && q)
  else true

def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,z => (((z>>>276)%4096==0xb6e)==expect b p q t) && moving b p q t z &&
    scan k (t+1) (applyWord (Watched.tick (Retry.Anchor.edge t) z) (change p q (t+1)))

def Verified := scan b p q 3168 0 (Retry.Anchor.Duet.seed (fuel b))=true

private theorem through {k d z : Nat} (h : Top (history b p q d) (-10) z)
    (v : scan b p q k d z=true) (t : Nat) (lo : d≤t) (hi : t<d+k) :
    ∃ y, Top (history b p q t) (-10) y ∧ moving b p q t y=true ∧
    (alarm.fires (history b p q t) ↔ expect b p q t=true) := by
  induction k generalizing d z with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at v
    by_cases g : t=d
    · subst t
      refine ⟨z,h,v.1.2,?_⟩
      rw [fires,show (266:Int)= -10+↑(276:Nat) by decide,Rounds.packed (h.higher 276),
        ←v.1.1,beq_iff_eq]
    apply ih _ v.2 (by omega) (by omega)
    rw [history]
    exact stepWord (Retry.Anchor.Duet.nextTop (wind b p q d) h) _

theorem fixed (v : Verified b p q) (t : Nat) :
    alarm.fires (history b p q t) ↔ expect b p q t=true := by
  by_cases e : t<3168
  · obtain ⟨_,_,_,g⟩ := through b p q (d:=0) (Retry.Anchor.Duet.beginTop _) v t (by omega) (by omega)
    exact g
  exact iff_of_false (permanent (wind b p q t) (by omega))
    (by simp [expect,show t≠444 by omega,show t≠2627 by omega])

theorem pins (v : Verified b p q) :
    history b p q 136 202=(b ^^ p) ∧
    history b p q 664 726=(b ^^ p ^^ q) ∧
    history b p q 2872 2930=(if b then p==q else p && q) := by
  have e := through b p q (d:=0) (k:=3168) (Retry.Anchor.Duet.beginTop _) v
  obtain ⟨_,a,h,_⟩ := e 136 (by decide) (by decide)
  obtain ⟨_,c,j,_⟩ := e 664 (by decide) (by decide)
  obtain ⟨_,g,k,_⟩ := e 2872 (by decide) (by decide)
  simp only [moving,beq_iff_eq] at h j k
  exact ⟨(a 212).trans (by simpa using h),(c 736).trans (by simpa using j),
    (g 2940).trans (by simpa using k)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
