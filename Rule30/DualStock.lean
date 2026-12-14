import Rule30.DualTouch

/-!
After the finite list, every packet copies the second register into
the first and writes NAND of the two old registers into the second.
The three nonzero pairs form a cycle on a single fixed background.
-/
namespace Rule30.Twin.Dual
open RingScan

def feedback (s : Pair) : Pair := ⟨s.b,!(s.a && s.b)⟩

def blankProgram : Program := fun _ => feedback

def jobs (w : List Update) : Program := fun i => (w[i]?).getD feedback

def background := input blankProgram zero

def build (w : List Update) (s : Pair) : Row := row (input (jobs w) s)

theorem after_list (w : List Update) (k : Nat) (h : w.length≤k) :
    jobs w k=feedback := by
  rw [jobs,List.getElem?_eq_none h];rfl

theorem before_end (w : List Update) (k : Nat) (h : k<w.length) : jobs w k=w[k] := by
  rw [jobs,List.getElem?_eq_getElem h];rfl

theorem stock (w : List Update) (s : Pair) :
    ∀ i≥40+82*w.length,input (jobs w) s i=background i := by
  apply identical_later _ _ zero
  exact fun k h => after_list w k h

theorem left_period :
    ∃ b r,0<r ∧ b+r≤40+2^82 ∧ Repeats background b r := by
  obtain ⟨b,r,h,l,p⟩ := periodic blankProgram 1 (by decide) rfl
  refine ⟨40+b,r,h,by rw [Nat.mul_one] at l;omega,?_⟩
  intro i hi
  rw [background,input,put,put,if_neg (by omega),if_neg (by omega),
    show i+r-40=i-40+r by omega,p _ (by omega)]

theorem fixed :
    ∃ b r,0<r ∧ (∀ i≥b,background (i+r)=background i) ∧
    ∀ (w : List Update) (s : Pair), (∀ i>0,build w s i=false) ∧
      ∀ i≥40+82*w.length,build w s (-(i:Int))=background i := by
  obtain ⟨b,r,h,_,p⟩ := left_period
  refine ⟨b,r,h,p,?_⟩
  intro w s
  refine ⟨blank _,?_⟩
  intro i a
  rw [build,row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega,stock w s i a]

theorem rolling (w : List Update) (s : Pair) (h k : Nat) (a : w.length≤k) :
    let u := ports (view (jobs w) s h k) (address k)
    ports (view (jobs w) s h (k+1)) (address (k+1))=⟨u.b,!(u.a && u.b)⟩ := by
  dsimp only
  rw [update,after_list w k a]
  rfl

end Rule30.Twin.Dual
