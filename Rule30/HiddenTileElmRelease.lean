import Rule30.HiddenTileElmPick

/-! Twenty additional high sites suffice for the two directions.
All but the first bit of this output come from the stored
Mast profile, without a further code or control. -/
namespace Rule30.HiddenTile.Elm
open Fir (view Output)
open Reed (history)
open Ruler (frame)
open Oak (Strike)

def seed (b : Bool) := 2*Mast.fixed b 8+1
def source := view wall (-1)

variable {x z : Row} {b : Bool} {d j : Nat}

theorem profile (g : Mast.State b z 8)
    (a : ∀ i,-1≤i → i<20 → x i=z i) : Strip x (-1) (length b+5) (seed b) := by
  have n : length b+4≤Mast.base b ∧ length b≤16 ∧ Mast.base b≤Mast.width b :=
    by cases b <;> decide
  intro i l
  rw [a _ (by omega) (by omega),seed,show 2=2^1 by decide,
    Nat.testBit_two_pow_mul_add _ (by decide)]
  by_cases p : i<1
  · rw [if_pos p,show i=0 by omega]
    exact (g.1 0).trans (by decide)
  have f := g.2
  simp only [Mast.member,Bool.and_eq_true,beq_iff_eq] at f
  rw [if_neg p,←f.1,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
    Bool.true_and,Center.word_bit _ _ (by omega),
    show (-1:Int)+↑i=0+↑(i-1:Nat) by omega]

theorem high (p : Strip x (-1) (length b+5) (seed b))
    (q : Output (run x 3) b source) : Sent (view (run x 3) 1) b := by
  have r : Strip (frame x 0) (-1) (length b+5) (seed b) := by rwa [Ruler.origin]
  have z := r.next.next.next
  constructor
  · intro i l
    rw [view,q.2 _ (by omega),source,view,show -1+(1+i)=i by omega]
  intro i l
  by_cases e : i=0
  · rw [view,e,Int.natCast_zero,Int.add_zero,Int.add_zero,q.1]
    cases b <;> decide
  have a := z (i-1) (by omega)
  rw [frame,show (-1:Int)+↑(i-1:Nat)+↑(0+1+1+1:Nat)=1+(0+↑i) by omega] at a
  rw [view,a]
  exact (by decide +kernel : ∀ c,∀v : Fin (length c),v.val≠0 →
    (tick (tick (tick (seed c)))).testBit (v.val-1)=(payload c).testBit v.val)
      b ⟨i,l⟩ e

theorem release (g : Cedar.Ready x b source) : Sent (view (run x 4323) 1) b := by
  have a := profile (x:=run x 4320) (Cedar.stored b).2
    (fun i l h => g.agree _ _ (by omega) (by omega))
  have q := g.output
  rw [show (4323:Nat)=4320+3 from rfl,run_add] at q ⊢
  exact high a q

theorem canceled (g : Cedar.Ready x true source) (c : Strike d j) :
    Sent (view (history x d j 4323) 1) false := by
  have a := profile (x:=history x d j 4320) c.stored.2 (by
    intro i l h
    apply Birch.editCone
    intro k v u
    rw [g _ (by omega),Cedar.source,if_neg (by omega)])
  have q := g.edited (by have := c.early;omega : d≤4320) c.stored
  rw [show (4323:Nat)=4320+3 from rfl,Birch.editResume _ _ _ _ _ (by have := c.early;omega)] at q ⊢
  exact high a q

end Rule30.HiddenTile.Elm
