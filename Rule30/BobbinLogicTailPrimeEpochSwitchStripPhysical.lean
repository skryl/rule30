import Rule30.BobbinLogicTailPrimeEpochSwitchStripWord
import Rule30.CouplerStripeGate

/-! A finite live interval between the same two periodic backgrounds
at every tick. Its west boundary is intrinsic to the physical row. -/
namespace Rule30.WriteChain.Strip

def stripe : Row := fun i => decide (i%2=0)

def seed (w : Word) : Row := fun j =>
  if j≤0 then stripe j else atBit w (j-1).toNat

def Paint (x : Row) (i : Nat) (w : Word) :=
  (∀j : Int,j≤2*↑i → x j=stripe j) ∧
  (∀j : Nat,x (2*↑i+1+↑j)=atBit w j)

theorem alternating : Coupler.Stripe.Alt stripe := by
  intro i
  rw [Bool.eq_iff_iff]
  simp [stripe] <;> omega

theorem high (i : Nat) : stripe (2*↑i)=true := by
  simp [stripe] <;> omega

theorem low (i : Nat) : stripe (2*↑i+1)=false := by
  rw [alternating _,high]
  rfl

theorem started (w : Word) : Paint (seed w) 0 w := by
  constructor
  · intro j l
    rw [seed,if_pos (by omega)]
  intro j
  rw [seed,if_neg (by omega),show (2*↑(0:Nat)+1+↑j-1:Int).toNat=j by omega]

variable {x : Row} {i k n : Nat} {w y : Word}

theorem Paint.next (h : Paint x i w) : Paint (step x) i (raw true w) := by
  constructor
  · intro j l
    by_cases e : j=2*↑i
    · rw [e,step,h.1 _ (by omega),h.1 _ (by omega),alternating.left,high]
      rfl
    rw [step,h.1 _ (by omega),h.1 _ l,h.1 _ (by omega)]
    exact congrFun alternating.stable _
  intro j
  have l : x (2*↑i+1+↑j-1)=atBit (true::w) j := by
    cases j with
    | zero => rw [show 2*↑i+1+↑(0:Nat)-1=2*↑i by omega,h.1 _ (by omega),high];rfl
    | succ j =>
      rw [show 2*↑i+1+↑(j+1:Nat)-1=2*↑i+1+↑j by omega,h.2]
      rfl
  rw [atRaw,step,l,h.2,show 2*↑i+1+↑j+1=2*↑i+1+↑(j+1:Nat) by omega,h.2]

theorem Paint.drop (h : Paint x i (false::true::w)) : Paint x (i+1) w := by
  constructor
  · intro j l
    by_cases s : j≤2*↑i
    · exact h.1 j s
    rcases show j=2*↑i+1 ∨ j=2*↑i+2 by omega with rfl|rfl
    · rw [low]
      simpa using h.2 0
    rw [alternating.two,high,show 2*↑i+2=2*↑i+1+↑(1:Nat) by omega,h.2]
    rfl
  intro j
  rw [show 2*↑(i+1:Nat)+1+↑j=2*↑i+1+↑(j+2:Nat) by omega,h.2]
  rfl

theorem Paint.pads (h : Paint x i (pad n w)) : Paint x (i+n) w := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih =>
    rw [show i+(n+1)=i+1+n by omega]
    exact ih h.drop

theorem running (w : Word) (t : Nat) : Paint (run (seed w) t) (place w t) (evolve w t) := by
  induction t with
  | zero => exact started _
  | succ t ih =>
    rw [run,place,evolve]
    apply Paint.pads
    have e : pad (skip (evolve w t)) (tick (evolve w t))=raw true (evolve w t) := join _
    rw [e]
    exact ih.next

theorem normal.miss (h : normal w) : atBit w 0≠false ∨ atBit w 1≠true := by
  cases w with
  | nil => exact Or.inr (by simp [atBit])
  | cons a w =>
    cases a with
    | true => exact Or.inl (by simp [atBit])
    | false =>
      cases w with
      | nil => exact Or.inr (by simp [atBit])
      | cons b w =>
        cases b with
        | false => exact Or.inr (by simp [atBit])
        | true =>
          have l := congrArg List.length (join w)
          have g : trim w=false::true::w := h
          rw [padSize,g,List.length_cons,List.length_cons] at l
          omega

theorem Paint.first (h : Paint x i w) (m : normal w) :
    x (2*↑i+1)≠stripe (2*↑i+1) ∨ x (2*↑i+2)≠stripe (2*↑i+2) := by
  rw [low,alternating.two,high]
  have a : x (2*↑i+1)=atBit w 0 := by simpa using h.2 0
  have b : x (2*↑i+2)=atBit w 1 := by
    rw [show 2*↑i+2=2*↑i+1+↑(1:Nat) by omega,h.2]
  rw [a,b];exact m.miss

theorem Paint.locate (h : Paint x i w) (m : normal w) (g : Paint x k y) : k≤i := by
  apply Classical.byContradiction
  intro c
  rcases h.first m with a|a <;> exact a (g.1 _ (by omega))

theorem Paint.unique (h : Paint x i w) (m : normal w) (u : Final true w)
    (g : Paint x k y) (n : normal y) (v : Final true y) : i=k ∧ w=y := by
  have e := Nat.le_antisymm (g.locate n h) (h.locate m g)
  subst k
  exact ⟨rfl,u.eq v fun j => (h.2 j).symm.trans (g.2 j)⟩

theorem faithful {t : Nat} (m : normal w) (u : Final true w)
    (n : normal y) (v : Final true y) (e : run (seed w) t=run (seed y) t) : w=y := by
  have h := running w t
  rw [e] at h
  exact retained m n (h.unique (m.always t) (u.always t) (running y t)
    (n.always t) (v.always t)).2

end Rule30.WriteChain.Strip
