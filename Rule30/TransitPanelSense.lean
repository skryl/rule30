import Rule30.TransitPanelCoverage

/-!
A physical programmable response beyond the output D. The cell E
receives D exactly on an arbitrary predicate of the two operands.
Its other toggle is independent of both D and E.
-/
namespace Rule30.Transit.Panel
open Ruler Packed

abbrev Test := Bool → Bool → Bool

def aim (g : Test) (r t : Nat) (a b : Bool) :=
  bit (response a b false) r t ^^ g a b

def signal (g : Test) (r t : Nat) :=
  senses (aim g r t false false) (aim g r t true false)
    (aim g r t false true) (aim g r t true true) (parity t)

def checkAt (g : Test) (r t : Nat) :=
  find (signal g r t) r finish (ticks-finish)

variable {x y : Row} {r t n : Nat} {j : Int}

theorem checkAt.hit (g : Test) (t : Nat) (hr : r<32) :
    Hit (signal g r t) r finish (ticks-finish) (checkAt g r t) :=
  seek 9 hr (detected _ _ _ _ _)

theorem checkAt.bounds (g : Test) (t : Nat) (hr : r<32) :
    finish≤checkAt g r t ∧ checkAt g r t<ticks :=
  ⟨(hit g t hr).1,(hit g t hr).2.1⟩

private theorem sensed (g : Test) (a b c : Bool) (hr : r<32) (ht : t<ticks) :
    bit (response a b c) r (checkAt g r t)=(bit (response a b c) r t ^^ g a b) := by
  have w := (checkAt.hit g t hr).2.2
  have hi := (checkAt.bounds g t hr).2
  simp only [signal,senses,bit,Nat.testBit_and,Bool.and_eq_true] at w
  obtain ⟨⟨⟨⟨⟨⟨⟨s0,s1⟩,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩,s7⟩ := w
  rw [affine a b c hr ht,show ∀ a b c : Bool, (a ^^ b ^^ c)=(a ^^ c ^^ b) by decide,
    ← aim]
  cases c <;> cases b <;> cases a <;> simp only [Bool.false_and,Bool.true_and,Bool.xor_false] <;>
    first | exact accept_bit hr hi s0 | exact accept_bit hr hi s1 |
      exact accept_bit hr hi s2 | exact accept_bit hr hi s3 |
      exact accept_bit hr hi s4 | exact accept_bit hr hi s5 |
      exact accept_bit hr hi s6 | exact accept_bit hr hi s7

def Above (x y : Row) (j : Int) := ∀ k>j-3, x k=y k

private theorem change (u v a b c : Bool) :
    ((u ^^ (a || c)) ^^ (v ^^ (b || c)))=((u ^^ v) ^^ ((a ^^ b) && !c)) := by
  exact (show ∀ u v a b c : Bool,
    ((u ^^ (a || c)) ^^ (v ^^ (b || c)))=((u ^^ v) ^^ ((a ^^ b) && !c)) by decide) _ _ _ _ _

private theorem memory (h : Above x y j) (d : Nat) :
    ((cells (frame x d) j).d ^^ (cells (frame y d) j).d)=
      ((cells x j).d ^^ (cells y j).d) := by
  induction d with
  | zero => rw [origin,origin]
  | succ d ih =>
    have same' := same (a:=j-2) (fun k u => h k (by omega)) d
    rw [add,add,tick,tick]
    simp only [Cells.step,cells,same' _ (show j-2≥j-2 by omega),
      same' _ (show j-1≥j-2 by omega)]
    rw [show ∀ a b c : Bool, (a ^^ c ^^ (b ^^ c))=(a ^^ b) by decide]
    exact ih

private theorem relative (h : Driven x j r) (fit : Above (frame x t) y j) (lt : t+n<ticks) :
    let s := cells x j
    let q := bit (response s.a s.b s.c) r
    (listen (frame x (t+n)) j ^^ listen (frame y n) j) =
      ((listen (frame x t) j ^^ listen y j) ^^
        (((cells (frame x t) j).d ^^ (cells y j).d) && (q (t+n) ^^ q t))) := by
  dsimp only
  induction n with
  | zero => simp [origin]
  | succ n ih =>
    have eq : (cells (frame (frame x t) n) j).c=(cells (frame y n) j).c :=
      same (a:=j-2) (fun k u => fit k (by omega)) n (j-2) (Int.le_refl _)
    rw [← Nat.add_assoc,add _ (t+n),add y,hear,hear,add _ t n,← eq,change,
      memory fit,← add,ih (by omega),response_step (t:=t+n) _ _ _ h.1 (by omega)]
    have c : (cells (frame x (t+n)) j).c=
        bit (C (cells x j).a (cells x j).b (cells x j).c) r (t+n) := by
      rw [h.trace (by omega)];rfl
    rw [c]
    exact (show ∀ a b c d e : Bool, ((a ^^ (b && (c ^^ d))) ^^ (b && !e))=
      (a ^^ (b && (c ^^ !e ^^ d))) by decide) _ _ _ _ _

/-- A calibration function of the strict upper suffix. -/
def bias (x : Row) (j : Int) (d : Nat) :=
  listen (frame (fun k => if k>j-3 then x k else false) d) j

def Captures (x : Row) (j : Int) (d : Nat) (p : Bool) :=
  ∀ y, Above x y j → listen (frame y d) j=(listen y j ^^ bias x j d ^^ ((cells y j).d && p))

theorem Driven.captures (h : Driven x j r) (g : Test) (ht : t<finish) :
    Captures (frame x t) j (checkAt g r t-t) (g (cells x j).a (cells x j).b) := by
  let u := checkAt g r t
  have lo : t≤u := Nat.le_trans (Nat.le_of_lt ht) (checkAt.bounds g t h.1).1
  have hi : u<ticks := (checkAt.bounds g t h.1).2
  have eq : t+(u-t)=u := Nat.add_sub_of_le lo
  have compare (y : Row) (hy : Above (frame x t) y j) :
      (listen (frame x u) j ^^ listen (frame y (u-t)) j) =
        ((listen (frame x t) j ^^ listen y j) ^^
          (((cells (frame x t) j).d ^^ (cells y j).d) && g (cells x j).a (cells x j).b)) := by
    have v := relative (n:=u-t) h hy (by omega)
    dsimp only at v
    rw [eq,sensed g _ _ _ h.1 (show t<ticks by omega),
      show ∀ a b : Bool, (a ^^ b ^^ a)=b by decide] at v
    exact v
  intro y hy
  let z := fun k => if k>j-3 then frame x t k else false
  have a := compare y hy
  have b := compare z (fun k u => by simp [z,u])
  change (listen (frame x u) j ^^ bias (frame x t) j (u-t))= _ at b
  rw [show listen z j=false by simp [z,listen,show ¬j-4>j-3 by omega],
    show (cells z j).d=false by simp [z,cells],Bool.xor_false,Bool.xor_false] at b
  exact (show ∀ v e x y s t p f : Bool,
    (v ^^ e)=((x ^^ y) ^^ ((s ^^ t) && p)) → (v ^^ f)=(x ^^ (s && p)) →
      e=(y ^^ f ^^ (t && p)) by decide) _ _ _ _ _ _ _ _ a b

end Rule30.Transit.Panel
