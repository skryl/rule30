import Rule30.WatchHeadCanalDyad

/-! One fixed fifteen-cell window for the whole execution. The
packed scan includes the tick of each intervention. A steering
invariant excludes all later occurrences. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Flare.Retry
open Fast (Top)
open Center.Reverse (word short)

def alarm : Detector := ⟨749,
  [true,false,true,false,false,false,true,false,false,false,true,true,true,true,true],by decide⟩

theorem pattern : ∀ i : Fin 15,alarm.pattern.get i=(31813:Nat).testBit i.val := by decide +kernel

theorem fires (x : Row) : alarm.fires x ↔ Center.Reverse.word x 749 15=31813 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<15
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (pattern ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 15≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 749 15) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 31813<2^15 by decide) p)]
  intro h i
  rw [pattern i,←h,Center.word_bit x _ (show i.val<15 from i.isLt)]
  rfl

theorem absent : ∀ r : Fin 137,¬∀ i : Fin 15,
    Quick.Seven.Library.Steer.base (↑r.val+↑i.val)=(31813:Nat).testBit i.val := by decide +kernel

theorem permanent {x : Row} {t : Nat} (h : Anchor.Wind x t) (l : 8514≤t) : ¬alarm.fires x := by
  intro f
  let d : Int := 749-(↑(t/11:Nat)+25*↑(t%11:Nat))
  apply absent ⟨(d%137).toNat,by omega⟩
  intro i
  have q : x ↑(749+i.val:Nat)=(31813:Nat).testBit i.val := by
    rw [Int.natCast_add]
    exact (f i).trans (pattern i)
  rw [h.2 _ (by omega),Anchor.lane,if_pos (by omega)] at q
  change Quick.Seven.Library.Steer.base (↑(d%137).toNat+↑i.val)=_
  unfold Quick.Seven.Library.Steer.base at q ⊢
  rwa [show (↑(d%137).toNat+↑i.val:Int)%137=
    (↑(749+i.val:Nat)-(↑(t/11:Nat)+25*↑(t%11:Nat)):Int)%137 by unfold d;omega]


def seen (z : Nat) := (z>>>759)%32768==31813

private theorem read {x : Row} {z : Nat} (h : Top x (-10) z) :
    alarm.fires x ↔ seen z=true := by
  rw [fires,show (749:Int)= -10+↑(759:Nat) by decide,
    Flare.Rounds.packed (h.higher 759),seen,beq_iff_eq]

def adjust (z : Nat) : Option Nat → Nat
  | none => z
  | some j => z ^^^ 2^(j+10)

private theorem changed {x : Row} {z : Nat} (h : Top x (-10) z) (c : Option Nat) :
    Top (update x c) (-10) (adjust z c) := by
  cases c with
  | none => exact h
  | some j =>
    intro i
    rw [update,adjust,Flare.Copy.flip,h i,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]

variable (a b p q : Bool)
def early := if b then 1235 else 966
def late := if a then 4787 else if p then 4572 else 7515

def event (t : Nat) := (!a && !p && t==early b) || (!b && !q && t==late a p)

def next (d z : Nat) :=
  adjust (Watched.tick (Anchor.edge d) z) (block a b p q (d+1))

def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,d,z => (seen z==event a b p q d) && scan k (d+1) (next a b p q d z)

private theorem through {k d z : Nat} (h : Top (history a b p q d) (-10) z)
    (v : scan a b p q k d z=true) (t : Nat) (lo : d≤t) (hi : t<d+k) :
    alarm.fires (history a b p q t) ↔ event a b p q t=true := by
  induction k generalizing d z with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true,beq_iff_eq] at v
    by_cases e : t=d
    · rw [e,read h,v.1]
    apply ih _ v.2 (by omega) (by omega)
    rw [history]
    exact changed (Anchor.Duet.nextTop (wind a b p q d) h) _

def Verified := scan a b p q 8514 0 (Anchor.Duet.seed (fuel a b))=true

theorem checked (h : Verified a b p q) (t : Nat) :
    alarm.fires (history a b p q t) ↔
      (a=false ∧ p=false ∧ t=early b) ∨ (b=false ∧ q=false ∧ t=late a p) := by
  by_cases l : t<8514
  · rw [through a b p q (d:=0) (Anchor.Duet.beginTop _) h t (Nat.zero_le _) l,event]
    simp [and_assoc]
  refine iff_of_false (permanent (wind a b p q t) (by omega)) ?_
  unfold early late
  split <;> split <;> try split
  all_goals omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
