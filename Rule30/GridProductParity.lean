import Rule30.GridProductTape

/-!
Track four unedited runs obtained by independently varying two
adjacent input cells. At the second ray below the upper variable
the XOR of the four results reverses each tick. Thus a product
between adjacent literal inputs occurs at every odd delay, whatever
the rest of the row.
-/
namespace Rule30.Grid.Product

structure Square (x y z w : Row) (i : Int) : Prop where
  upper : Rightmost x y i
  upper' : Rightmost z w i
  lower : Rightmost x z (i-1)
  lower' : Rightmost y w (i-1)

def mixed (x y z w : Row) (i : Int) := x i ^^ y i ^^ z i ^^ w i

theorem after {x y z w : Row} {i : Int} (h : Square x y z w i) (n : Nat) :
    Square (run x n) (run y n) (run z n) (run w n) (i+↑n) := by
  refine ⟨h.upper.after n,h.upper'.after n,?_,?_⟩
  · rw [show i+↑n-1=i-1+↑n by omega]
    exact h.lower.after n
  rw [show i+↑n-1=i-1+↑n by omega]
  exact h.lower'.after n

theorem odd_or {a b c d u v : Bool} (h : a≠b) (e : c≠d) (f : u≠v) :
    ((a || u) ^^ (c || v) ^^ (b || u) ^^ (d || v))=true := by
  exact (show ∀ a b c d u v : Bool,a≠b → c≠d → u≠v →
    ((a || u) ^^ (c || v) ^^ (b || u) ^^ (d || v))=true by decide) _ _ _ _ _ _ h e f

theorem reverses {x y z w : Row} {i : Int} (h : Square x y z w i) :
    mixed (step x) (step y) (step z) (step w) (i-1)= !mixed x y z w (i-2) := by
  have p := odd_or h.lower.1 h.lower'.1 h.upper.1
  have f : ∀ a b c d u v r s : Bool,
      (u ^^ v ^^ r ^^ s)=true →
      (a ^^ u ^^ (b ^^ v) ^^ (c ^^ r) ^^ (d ^^ s))= !(a ^^ b ^^ c ^^ d) := by decide
  simp only [mixed,step,Int.sub_add_cancel,localRule,show i-1-1=i-2 by omega,
    ←h.lower.2 i (by omega),←h.lower'.2 i (by omega)]
  exact f _ _ _ _ _ _ _ _ p

theorem parity {x y z w : Row} {i : Int} (h : Square x y z w i) (n : Nat) :
    mixed (run x n) (run y n) (run z n) (run w n) (i+↑n-2)=
      (mixed x y z w (i-2) ^^ decide (n%2=1)) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,run,run,run,show i+↑(n+1:Nat)-2=i+↑n-1 by omega,reverses (after h n),ih]
    have q : decide ((n+1)%2=1)= !decide (n%2=1) := by
      by_cases p : n%2=1
      · simp [p,show (n+1)%2≠1 by omega]
      simp [p,show (n+1)%2=1 by omega]
    rw [q]
    exact (show ∀ a b : Bool,(!(a ^^ b))=(a ^^ !b) by decide) _ _

/-- No assumptions on the background. Only the two adjacent inputs
are varied, and the third lower ray initially agrees. -/
theorem product {x y z w : Row} {i : Int} (h : Square x y z w i)
    (g : mixed x y z w (i-2)=false) (n : Nat) :
    mixed (run x n) (run y n) (run z n) (run w n) (i+↑n-2)=decide (n%2=1) := by
  rw [parity h,g,Bool.false_xor]

end Rule30.Grid.Product
