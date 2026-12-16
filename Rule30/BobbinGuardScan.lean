import Rule30.BobbinGuard

/-! An effective initial-row test and a bound when even the
eastern endpoint and mask may vary, subject to a common period. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
set_option Elab.async false

def check (x g : Row) (l r : Int) :=
  decide (l<r) && (x l != g l) &&
    (List.range (r-l-1).toNat).all (fun i => x (l+1+↑i)==g (l+1+↑i))

def look (c : Clock) (a : Port) (j : Nat) :=
  check (frame c.x a.delay) a.pattern (c.tap j) a.stop

def West (x : Row) (b : Int) (p : Nat) := ∀ i≤b,x (i-↑p)=x i

theorem test (x g : Row) (l r : Int) : check x g l r=true ↔ Marks x g l r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
             List.mem_range,beq_iff_eq,Marks]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨a,b,?_⟩
    intro i u v
    have e := h (i-l-1).toNat (by omega)
    rwa [show l+1+↑(i-l-1).toNat=i by omega] at e
  rintro ⟨a,b,h⟩
  exact ⟨⟨a,b⟩,fun i e => h _ (by omega) (by omega)⟩

theorem effective (c : Clock) (a : Port) (j : Nat) :
    look c a j=true ↔ Ready c a j := by
  rw [look,test,canonical,determined (show Odd j (2^j) from ⟨0,by simp⟩)]

theorem height (c : Clock) (j : Nat) : c.tap j+↑j<c.d := by
  induction j with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero]
    exact Int.lt_of_not_ge (fun u => (c.change 0).1 (c.fixed _ _ u))
  | succ j ih => have := c.decrease j;omega

theorem move (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=localRule (frame x t i) (frame x t (i+1)) (frame x t (i+2)) := by
  rw [Ruler.add]
  change step (frame x t) (i+1)=_
  rw [step,show i+1-1=i by omega,show i+1+1=i+2 by omega]

theorem shifts {x : Row} {b : Int} {p : Nat} (h : West x b p) (t : Nat) :
    West (frame x t) (b-2*↑t) p := by
  induction t with
  | zero => simpa [Ruler.origin] using h
  | succ t ih =>
    intro i l
    rw [move,move,show i-↑p+1=i+1-↑p by omega,show i-↑p+2=i+2-↑p by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem periodicCut {c : Clock} {b : Int} {p j : Nat} {a : Port}
    (x : West c.x b p) (g : West a.pattern (a.stop-1) p) (l : 0<p)
    (w : c.tap j+↑p<a.stop) (h : Ready c a j) :
    ↑j+2≤c.d-b+2*↑a.delay+↑p := by
  have m := height c j
  have u := (determined (show Odd j (2^j) from ⟨0,by simp⟩)).mp (canonical.mp h)
  by_cases e : c.tap j+↑p≤b-2*↑a.delay
  · have r := shifts x a.delay _ e
    have z := g (c.tap j+↑p) (by omega)
    rw [show c.tap j+↑p-↑p=c.tap j by omega] at r z
    exact (u.2.1 (r.trans ((u.2.2 _ (by omega) w).trans z.symm))).elim
  omega

end Rule30.ForwardLoom.Bobbin.Guard
