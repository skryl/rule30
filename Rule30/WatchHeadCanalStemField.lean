import Rule30.WatchHeadCanalSproutResult
import Rule30.WatchHeadCanalTwo

/-! A family of finite raw program fields with identical
western traces. Every field has moving period two. At the
read tick its data are 1 followed by k+1 copies of 01. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Ruler (frame)
open Fast (Clock)
open Compass.Pulse (Word)

def field (k : Nat) (p : Bool) (i : Nat) :=
  if i=0 then p else decide (i=2*k+3 ∨ (i<2*k+3 ∧ i%2=p.toNat))

theorem rule (k : Nat) (p : Bool) (i : Nat) :
    localRule (field k p i) (field k p (i+1)) (field k p (i+2))=field k (!p) i := by
  cases p <;> by_cases h : i=0
  all_goals simp [field,localRule,h,Bool.toNat]
  all_goals
    apply Bool.eq_iff_iff.mpr
    have x (a b : Bool) : (a ^^ b)=true ↔ (a=true ∧ ¬b=true) ∨ (¬a=true ∧ b=true) := by cases a <;> cases b <;> decide
    simp only [x,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega

def replace (x : Row) (d : Int) (k : Nat) : Row :=
  fun i => if i<d then x i else field k false (i-d).toNat

def Header (x : Row) (d : Int) (k : Nat) :=
  ∀ i : Nat, x (d+↑i)=field k false i

theorem fresh (x : Row) (d : Int) (k : Nat) : Header (replace x d k) d k := by
  intro i
  rw [replace,if_neg (by omega),show (d+↑i-d).toNat=i by omega]

variable {x y : Row} {d : Int} {k r : Nat}

theorem Header.cycle (h : Header x d k) (t i : Nat) :
    frame x t (d+↑i)=field k (t%2==1) i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,h];rfl
  | succ t ih =>
    rw [Two.rule,show d+↑i+1=d+↑(i+1:Nat) by omega,
      show d+↑i+2=d+↑(i+2:Nat) by omega,ih,ih,ih,rule]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem Header.clock (h : Header x d k) (i : Int) (l : d≤i) :
    frame x 2 i=x i := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=d+↑j := ⟨(i-d).toNat,by omega⟩
  rw [h.cycle,h]
  rfl

theorem together (h : Header x d k) (g : Header y d r) (s : ∀ i<d, x i=y i)
    (t : Nat) (i : Int) (l : i≤d+1) : frame x t i=frame y t i := by
  have b (t : Nat) (i : Int) (a : d≤i) (v : i≤d+1) : frame x t i=frame y t i := by
    rcases (show i=d+↑(0:Nat) ∨ i=d+↑(1:Nat) by omega) with q|q <;>
      rw [q,h.cycle,g.cycle] <;> simp [field]
  induction t generalizing i with
  | zero =>
    by_cases e : d≤i
    · exact b 0 i e l
    exact s _ (by omega)
  | succ t ih =>
    by_cases e : d≤i
    · exact b (t+1) i e l
    rw [Two.rule,Two.rule,ih _ l,ih _ (by omega),ih _ (by omega)]

structure Match (x y : Row) (d : Int) : Prop where
  west : ∀ i<d, x i=y i
  left : ∃ k, Header x d k
  right : ∃ k, Header y d k

theorem Match.same (s : Match x y d) (t : Nat) (i : Int) (l : i≤d+1) :
    frame x t i=frame y t i :=
  together s.left.choose_spec s.right.choose_spec s.west t i l

theorem Match.atSite (s : Match x y d) (t : Nat) (i : Int) (l : i≤d+1+↑t) :
    run x t i=run y t i := by
  simpa [frame] using s.same t (i-↑t) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
