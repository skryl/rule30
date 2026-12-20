import Rule30.GridRevisitClockRailPairQuiet

/-!
Every aligned fast launch with 16 or more remaining records produces
a high followed by a low on one fixed column, exactly 10,695 ticks
apart. The observations differ by 15 complete carrier records.
-/
namespace Rule30.Grid.Revisit.ClockRail.Pair
open Cap
open HiddenTile.Restart (Past Bar)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 1500

variable {x y : Row} {w p r t m : Nat}
open RingScan (steps steps_add)
variable {s n d i k : Nat} {b : Bool}

theorem high (h : Launch y s n d i b)
    (g : t+10695=date i b k) (l : 16≤k)
    (e : s+d+date i b k+7=n+713*k) :
    Rule30.run y (d+t) (-6)=true := by
  let a := d+t
  have q : t≤date i b (k-16) := by
    cases b <;> simp only [date,speed,Bool.false_eq_true,if_false,if_true] at * <;> omega
  have v := (h.openEast a).word q 712 (by decide)
  rw [←steps_add,view _ _ _ _ (by unfold a;omega),
    show ↑(s+a:Nat)+↑(d+t:Nat)-↑(a+n+713*(k-16)+712:Nat)=(-6:Int) by omega,
    ←phase,show t%15=0 by rw [show_date] at g;omega] at v
  exact v.trans (by decide +kernel)

theorem low (h : Launch y s n d i b)
    (e : s+d+date i b k+7=n+713*k) :
    Rule30.run y (d+date i b k) (-6)=false := by
  let a := 2*(d+date i b k)+1
  have v := (h.openEast a).low k
  rw [←steps_add,view _ _ _ _ (by unfold a;omega),
    show ↑(s+a:Nat)+↑(d+date i b k:Nat)-↑(a+n+713*k-1:Nat)=(-6:Int) by unfold a;omega] at v
  exact v

def report (x : Row) (t : Nat) :=
  10695≤t ∧ Rule30.run x (t-10695) (-6)=true ∧ Rule30.run x t (-6)=false

theorem report.detect (h : report x t) : rings x :=
  ⟨t-10695,h.2.1,by rw [Nat.sub_add_cancel h.1];exact h.2.2⟩

theorem aligned (h : Launch y s n d i b) (p : Nat)
    (e : s+d+date i b k+7=n+713*k) (l : 22≤k)
    (z : d+date i b k≤r+225) : report (close y p r) (d+date i b k) := by
  have q : 10695≤date i b k := by
    cases b <;> simp only [date,speed,Bool.false_eq_true,if_false,if_true] <;> omega
  refine ⟨by omega,?_,?_⟩
  · rw [Cap.front _ (by omega),show d+date i b k-10695=d+(date i b k-10695) by omega]
    exact high h (by omega) (by omega) e
  rw [Cap.front _ (by omega)]
  exact low h e

theorem scale (h : Layout s n d p r k m) (g : Line y s n d p i false)
    {v : Nat} (e : m=i+218*v+44) :
    report (close y p r) (r-1913-10695*v) := by
  have l := h.edge
  have q := h.due
  have b := h.stock
  let u := k-15*v-3
  have time : r-1913-10695*v=d+date i false u := by
    simp only [date,speed,Bool.false_eq_true,if_false,u];omega
  rw [time]
  apply aligned g.run
  · simp only [date,speed,Bool.false_eq_true,if_false,u];omega
  · unfold u;omega
  · omega

theorem late (h : Layout s n d p r k m) (g : Line y s n d p i b)
    (v : m+34≤i ∨ b=true) : ¬rings (close y p r) :=
  silent ⟨by have := h.phase;have := h.due;omega,
    fun t u j _ l=> h.clock g v t u j l⟩

end Rule30.Grid.Revisit.ClockRail.Pair
