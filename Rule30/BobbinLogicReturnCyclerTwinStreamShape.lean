import Rule30.BobbinLogicReturnCyclerTwinStreamFan

/-! Every path in a finite binary decision tree has the same length.
The address can be different at every vertex. Just five extra copies
of the initial bank are needed for each level of the tree. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
set_option Elab.async false
set_option maxRecDepth 16000

theorem shapeMix {a b c d : Template} (h : Same a b) (j : Same c d) (k : Same a c) :
    Same (template (mix a b)) (template (mix c d)) := by
  induction k generalizing b d with
  | text =>
    cases h
    cases j
    exact Same.text _ _
  | copy =>
    cases h
    cases j
    exact Same.append (.append (.text _ _) .copy) (.text _ _)
  | append _ _ il ir =>
    cases h with
    | append h1 h2 =>
      cases j with
      | append j1 j2 => exact Same.append (il h1 j1) (ir h2 j2)

theorem shapeTest (p q : Digit) :
    Same (template (trigger p)) (template (trigger q)) := by
  have i : Same (template (.count 3)) (template (.count 3)) :=
    .append (.append (.text _ _) .copy) (.text _ _)
  have j : Same (template (translate Reel.Dial.four)) (template (translate Reel.Dial.four)) :=
    .append i (.append i (.append i i))
  exact .append (.append (.text _ _) (.append (.append i (.text _ _)) j)) (.text _ _)

theorem shapeBranch {a b c d : Template} (p q : Digit)
    (h : Same a b) (j : Same c d) (k : Same a c) :
    Same (branch p a b) (branch q c d) :=
  .append (.append (.text _ _) (.append (shapeMix h j k) (shapeTest p q))) (.text _ _)

theorem mixSlots {l r : Template} (h : Same l r) :
    slots (template (mix l r))=slots l := by
  induction h with
  | text | copy => rfl
  | append _ _ il ir => rw [mix,template,slots,il,ir,slots]

theorem branchSlots {l r : Template} (h : Same l r) (a : Digit) :
    slots (branch a l r)=slots l+5 := by
  change 0+(slots (template (mix l r))+5)+0=_
  rw [mixSlots h,Nat.zero_add,Nat.add_zero]

inductive Tree : Nat → Type
  | stop (u : Tape) : Tree 0
  | ask {n : Nat} (a : Digit) (l r : Tree n) : Tree (n+1)

def compile : {n : Nat} → Tree n → Template
  | _, .stop u => .append .copy (.text u)
  | _, .ask a l r => branch a (compile l) (compile r)

theorem shape {n : Nat} (x y : Tree n) : Same (compile x) (compile y) := by
  induction n with
  | zero =>
    cases x
    cases y
    exact .append .copy (.text _ _)
  | succ n ih =>
    cases x
    cases y
    exact shapeBranch _ _ (ih _ _) (ih _ _) (ih _ _)

theorem inventory {n : Nat} (x : Tree n) : slots (compile x)=1+5*n := by
  induction x with
  | stop => rfl
  | ask q s t i _ =>
    rw [compile,branchSlots (shape s t),i]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
