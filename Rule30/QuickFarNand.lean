import Rule30.QuickFarNandData

/-!
At the first latch, either bit is allowed in place of the distant OR.
The second latch receives the raw near bit even when this happens.
Either value supplied at that second latch combines with the distant
OR latch by NAND. A third single-site comparison at the result cell
determines the first selected command at the stationary receiver.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay.Far
open Return (Safe start half)

def Loaded (z : Row) (v u w : Bool) := Prefix z (panel v u w) 781
def send (z : Row) (q : Bool) := adjust z 7 165 q 1
def join (z : Row) (q a : Bool) := adjust (send z q) 155 72 a 5
def receive (z : Row) (q a b : Bool) := adjust (join z q a) 106 50 b 6

def path (z : Row) (q a b : Bool) (t : Nat) :=
  if t<7 then run z t
  else if t<163 then adjust z 7 165 q (t-7)
  else if t<274 then adjust (send z q) 155 72 a (t-163)
  else adjust (join z q a) 106 50 b (t-274)

variable {z : Row} {v u w : Bool}

theorem Loaded.firstLeg (h : Loaded z v u w) (q : Bool) :
    Prefix (send z q) (packet v u w q) 773 :=
  Prefix.shift h (boot v u w).1 (by decide) q (by decide : 1≤165)
    (by decide : (7+1)%8=0) (by decide)

theorem Loaded.secondLeg (h : Loaded z v u w) (q a : Bool) :
    Prefix (join z q a) (gate v u w q a) 613 :=
  (h.firstLeg q).shift (forward v u w q).1 (by decide) a (by decide : 5≤72)
    (by decide : (155+5)%8=0) (by decide)

theorem Loaded.thirdLeg (h : Loaded z v u w) (q a b : Bool) :
    Prefix (receive z q a b) (result v u w q a b) 501 :=
  (h.secondLeg q a).shift (combine v u w q a).1 (by decide) b (by decide : 6≤50)
    (by decide : (106+6)%8=0) (by decide)

theorem Loaded.far (h : Loaded z v u w) : run z 7 166=(u||w) := by
  rw [(Prefix.same h).flow (by decide : 7+166≤781) 166 (by decide),
    drive (boot v u w).1]
  exact (boot v u w).2.2

theorem Loaded.near (h : Loaded z v u w) (q : Bool) : run (send z q) 155 73=v := by
  rw [(h.firstLeg q).same.flow (by decide : 155+73≤773) 73 (by decide),
    drive (forward v u w q).1]
  exact (forward v u w q).2.2.1

theorem Loaded.nand_gate (h : Loaded z v u w) (q a : Bool) :
    run (join z q a) 106 51=nand a q := by
  rw [(h.secondLeg q a).same.flow (by decide : 106+51≤613) 51 (by decide),
    drive (combine v u w q a).1]
  exact (combine v u w q a).2.2.1

theorem Loaded.ordinary (h : Loaded z v u w) : First z (due v u w) (nand v (u||w)) :=
  Prefix.hit h (by unfold due;have := duration v u w (u||w) v;omega)
    (boot v u w).1 (boot v u w).2.1

theorem Loaded.select (h : Loaded z v u w) (q : Bool) :
    First (send z q) (arrive v u w q v-8) (nand v q) :=
  (h.firstLeg q).hit (by have := duration v u w q v;omega)
    (forward v u w q).1 (forward v u w q).2.1

theorem Loaded.compute (h : Loaded z v u w) (q a : Bool) :
    First (join z q a) (arrive v u w q a-168) (nand a q) :=
  (h.secondLeg q a).hit (by have := duration v u w q a;omega)
    (combine v u w q a).1 (combine v u w q a).2.1

theorem Loaded.returned (h : Loaded z v u w) (q a b : Bool) :
    First (receive z q a b) (when v u w q a b-280) b :=
  (h.thirdLeg q a b).hit (by have := times v u w q a b;omega)
    (respond v u w q a b).1 (respond v u w q a b).2

theorem adjusted (z : Row) (p k : Nat) (v : Bool) (d n : Nat) :
    adjust z p k v (d+n)=run (adjust z p k v d) n := run_add _ _ _

theorem Loaded.first (h : Loaded z v u w) (q a b : Bool) :
    (token b).fires (path z q a b (when v u w q a b)) ∧
    ∀ i, i<when v u w q a b → ∀ c, ¬(token c).fires (path z q a b i) := by
  have l := times v u w q a b
  constructor
  · rw [path,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      show when v u w q a b-274=6+(when v u w q a b-280) by omega,adjusted]
    exact (h.returned q a b).token
  intro i hi c
  have lo := duration v u w (u||w) v
  have mid := duration v u w q v
  have enough := duration v u w q a
  rw [path]
  split
  · exact h.ordinary.earlier _ (by unfold due;omega) c
  split
  · by_cases e : i<8
    · exact (adjust_same z 7 165 q (by omega : i-7+8≤165)).no_token (by decide)
        (h.ordinary.earlier _ (by unfold due;omega) c)
    rw [show i-7=1+(i-8) by omega,adjusted]
    exact (h.select q).earlier _ (by omega) c
  split
  · by_cases e : i<168
    · exact (adjust_same (send z q) 155 72 a (by omega : i-163+8≤72)).no_token
        (by decide) ((h.select q).earlier _ (by omega) c)
    rw [show i-163=5+(i-168) by omega,adjusted]
    exact (h.compute q a).earlier _ (by omega) c
  by_cases e : i<280
  · exact (adjust_same (join z q a) 106 50 b (by omega : i-274+8≤50)).no_token
      (by decide) ((h.compute q a).earlier _ (by omega) c)
  rw [show i-274=6+(i-280) by omega,adjusted]
  exact (h.returned q a b).earlier _ (by omega) c

theorem actual (z : Row) (p k : Nat) (v : Bool) (a : run z p (1+↑k)=v) (d : Nat) :
    adjust z p k v d=run z (p+d) := by
  rw [adjust,←a,putAt_same,run_add]

theorem Loaded.natural_send (h : Loaded z v u w) : send z (u||w)=run z 8 :=
  actual z 7 165 _ h.far 1

theorem Loaded.natural_join (h : Loaded z v u w) : join z (u||w) v=run z 168 := by
  rw [join,actual (send z (u||w)) 155 72 v (h.near (u||w)),h.natural_send,←run_add]

theorem Loaded.natural (h : Loaded z v u w) (t : Nat) :
    path z (u||w) v (nand v (u||w)) t=run z t := by
  rw [path]
  split
  · rfl
  split
  · rw [actual z 7 165 (u||w) h.far,show 7+(t-7)=t by omega]
  split
  · rw [actual (send z (u||w)) 155 72 v (h.near (u||w)),h.natural_send,←run_add,show 8+(155+(t-163))=t by omega]
  rw [actual (join z (u||w) v) 106 50 _ (h.nand_gate (u||w) v),h.natural_join,←run_add,show 168+(106+(t-274))=t by omega]

end Rule30.Quick.Dispatch.Feed.Relay.Far
