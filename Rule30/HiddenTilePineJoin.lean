import Rule30.HiddenTilePineGate

/-! The lower installation uses the independent tape bit b and a
selector polarity. The incoming selector generates the 2675 cells
above the blank margin, with no constraints on its high continuation. -/
namespace Rule30.HiddenTile.Pine
open Fir (view view_run view_under)
open Restart (under)
set_option exponentiation.threshold 2000

def template (b : Bool) (h : Int) (y : Row) : Row := fun i =>
  if i<h-4321 then under clock h 4321 (Fir.tail h y) i
  else Mast.start false false b (i-h)

def prepare (j : Int) (c b : Bool) (y : Row) :=
  lift j c (template b (j-7157) y)

def Entry (x : Row) (j : Int) (s c b : Bool) (y : Row) :=
  x j=s ∧ Below x j (prepare j c b y)

variable {x y : Row} {s c b : Bool} {j : Int}

theorem underView (h : Int) (y : Row) :
    Fir.tail 0 (view y h)=view (Fir.tail h y) h := by
  funext i
  rw [Fir.tail,view,Fir.tail,view_under,Int.zero_add]
  split
  · rw [if_pos (by omega),view]
  rw [if_neg (by omega)]

theorem high (s b : Bool) (i : Int) (l : 1665≤i) :
    Mast.row (seed s b) i=(pulse s).testBit (i-1665).toNat := by
  rw [Mast.row,if_neg (by omega),seed,Nat.testBit_two_pow_mul_add _
    (by cases b <;> decide +kernel),if_neg (by omega),show i.toNat-1665=(i-1665).toNat by omega]

theorem low (s b : Bool) (i : Int) (l : i<1665) :
    Mast.row (seed s b) i=Mast.start false false b i := by
  rw [Mast.start,Mast.row,Mast.row]
  split
  · rfl
  rw [seed,Nat.testBit_two_pow_mul_add _ (by cases b <;> decide +kernel),if_pos (by omega)]

theorem Entry.ready (g : Entry x j s c b y) :
    Ready (view (run x 5492) (j-7157)) (s ^^ c) b (view y (j-7157)) := by
  obtain ⟨l,r⟩ := lifted g.2 g.1
  intro i hi
  rw [view,source]
  by_cases e : i<1665
  · rw [l _ (by omega),template,low _ _ _ e,underView,view_under,Int.add_zero,view]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega),show j-7157+i-(j-7157)=i by omega]
  rw [if_neg (by omega),high _ _ _ (by omega),
    show j-7157+i=j-5492+↑(i-1665).toNat by omega]
  exact r _ (by omega)

theorem Entry.output (g : Entry x j s c b y) :
    run x 9815 (j-7156)=((s ^^ c) && b) ∧ Below (run x 9815) (j-7156) y := by
  have w := g.ready.output
  rw [view_run,←run_add] at w
  constructor
  · simpa only [view,show j-7157+1=j-7156 by omega] using w.1
  intro i hi
  have z := w.2 (i-(j-7157)) (by omega)
  simpa only [view,show j-7157+(i-(j-7157))=i by omega] using z

end Rule30.HiddenTile.Pine
