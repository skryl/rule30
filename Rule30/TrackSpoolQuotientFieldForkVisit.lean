import Rule30.TrackSpoolQuotientFieldForkCheck

/-!
The gate presented to a visitor has exactly two raw operands at
the same time. Changing the one local operand preserves the entire
incoming pulse and the entire next section.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave
open HiddenFollow.Phase (eff)
open HiddenTile.Relay (put)

def supply (j : Int) (b : Bool) (w : Row) := load .ba (cell b) j w
def Ready (z : Row) (j : Int) (q b : Bool) (w : Row) :=
  Edge z j .b (incoming q) ∧ ∀r,r<j → z r=supply j b w r

variable {z w : Row} {j : Int} {q b : Bool}

theorem control (h : Edge z j .b (incoming q)) : z j=q := by
  cases q
  · have e := h.2.1 0 (by decide)
    change Ruler.frame z 0 _=_ at e
    rw [Ruler.origin,Int.natCast_zero,Int.add_zero] at e
    exact e.trans (by decide)
  obtain ⟨a,r,v⟩ := (h.1 0 (by decide)).small
  have e := r 0 (by decide)
  rw [Ruler.origin,Int.natCast_zero,Int.add_zero] at e
  exact e.trans ((by decide : ∀a : Fin 4,eff a.val=HiddenFollow.Phase.pair 30 →
    a.val.testBit 0=true) a v)

theorem operands (h : Ready z j q b w) : z j=q ∧ z (j-19)=b := by
  refine ⟨control h.1,?_⟩
  rw [h.2 _ (by omega),supply,load,if_neg (by omega),
    show (j-19-(j-1194)).toNat=1175 by omega]
  cases b <;> decide +kernel

set_option exponentiation.threshold 1400 in
theorem bit (d : Bool) (n : Nat) (l : n≠1175) : (cell d).testBit n=blank.testBit n := by
  cases d
  · rfl
  rw [cell,if_pos rfl,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega)]
  simp

theorem assign (h : Ready z j q b w) (d : Bool) :
    Ready (put z (j-19) d) j q d w := by
  have y : ∀r≥j,put z (j-19) d r=z r := by
    intro r l
    rw [put,if_neg (by omega)]
  refine ⟨⟨?_,?_,h.1.2.2⟩,?_⟩
  · intro t l
    obtain ⟨a,r,v⟩ := h.1.1 t l
    exact ⟨a,fun n e => (Ruler.same y _ _ (by omega)).trans (r n e),v⟩
  · intro n l
    exact (Ruler.same y _ _ (by omega)).trans (h.1.2.1 n l)
  intro r l
  rw [put,supply,load]
  by_cases e : r=j-19
  · rw [if_pos e,e,if_neg (by omega),show (j-19-(j-1194)).toNat=1175 by omega]
    cases d <;> decide +kernel
  rw [if_neg e,h.2 r l,supply,load]
  by_cases a : r<j-1194
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a,bit _ _ (by omega),bit _ _ (by omega)]

theorem receive (h : Ready z j q b w) :
    Edge (run z 879) (j-315) .a (pair q b) ∧ ∀r,r<j-315 → run z 879 r=w r :=
  deliver h.1 h.2 (checked q b)

theorem changed (h : Ready z j q b w) (d : Bool) :
    let z' := put z (j-19) d
    (∀r,r≠j-19 → z' r=z r) ∧ (z' j=q ∧ z' (j-19)=d) ∧
    Edge (run z' 879) (j-315) .a (pair q d) ∧ ∀r,r<j-315 → run z' 879 r=w r :=
  ⟨fun _ e => if_neg e,operands (assign h d),receive (assign h d)⟩

end Rule30.TrackSpool.Quotient.Field.Fork
