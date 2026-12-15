import Rule30.DoubleTapeRepeat

/-! Unbounded changing memory beneath the recurring commands. A pair
of successive carry rays performs a conditional toggle at every scale.
The two naturally occurring input bands can be varied with an arbitrary
target bit, isolating the control from the cells below it. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler
open Transit.Front (Rays sample find)

variable {x y : Row} {a t : Nat} {j : Int} {r : Nat → Int}

/-- The growing marker rules out a full return, even after the entire
upper command region has returned. This argument works at every scale. -/
theorem carryRays (bank : Bank x a) (ret : Returns x j (2020*t)) (pos : 0<t) :
    ∃ r, Rays x (2020*t) r ∧
      ∀ k : Nat, leftCell a-1818*↑(t*2^k:Nat)≤r k ∧ r k<j := by
  have mismatch (m : Nat) (hi : 0<m) :
      frame x (2020*m) (leftCell a-1818*m)≠x (leftCell a-1818*m) := by
    rw [frame,show leftCell a-1818*m+↑(2020*m:Nat)=leftCell (a+m) by unfold leftCell;omega,
      (bank.grow m).gap.2,bank.gap.1 _ (by omega),stock,
      bit.same (j:=93) (by unfold leftCell;omega)]
    decide
  have tap (k : Nat) : ∃ i, Rightmost (frame x (2020*t*2^k)) x i ∧
      leftCell a-1818*↑(t*2^k:Nat)≤i ∧ i<j := by
    have d := mismatch _ (Nat.mul_pos pos (Nat.two_pow_pos k))
    rw [←Nat.mul_assoc] at d
    have e := ret.repeatAt (2^k) 0
    rw [Nat.add_zero,Ruler.origin] at e
    obtain ⟨i,h⟩ := exists_rightmost (r:=j-1) (fun eq => d (congrFun eq _))
      (fun u hi => e u (by omega))
    exact ⟨i,h,Int.le_of_not_gt (fun hi => d (h.2 _ hi)),
      Int.lt_of_not_ge (fun hi => h.1 (e i hi))⟩
  exact ⟨fun k => Classical.choose (tap k),fun k => (Classical.choose_spec (tap k)).1,
    fun k => (Classical.choose_spec (tap k)).2⟩

/-- The upper commands reproduce the same trace every period. At the
same checkpoints a separate set of raw taps recovers the sweep index,
at every width and at every chosen within-sweep observation time. -/
theorem cycles (w a n b c : Nat) (p s d : Bool)
    (room : a+9*2^n+9≤w) (lt : c<2^n) :
    let x := triple w a n b c p s d
    let t := period w n b
    ∃ r, Rays x t r ∧ (∀ k, r k<lower w n-5) ∧
      ∀ u m : Nat,
        (∀ j≥lower w n-5, frame x (u+t*m) j=frame x u j) ∧
        ∀ width, find x t r 0 u (sample x t r 0 u m) width=m%2^width := by
  have h := (triple.start w a n b c p s d room lt).1.left
  have q := restored w a n b c p s d
  obtain ⟨r,v,lim⟩ := carryRays h (t:=2^depth w n b) q (Nat.two_pow_pos _)
  refine ⟨r,v,fun k => (lim k).2,?_⟩
  intro u m
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm]
    exact q.repeatAt m u
  intro width
  apply v.unique (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro k hk
  have e := v.periodic 0 u (m%2^width) width (m/2^width) k hk
  rw [Nat.mod_add_div] at e
  exact e.symm

/-- A fixed polarity for each pair and phase. -/
def bias (x : Row) (t : Nat) (r : Nat → Int) (i u : Nat) : Bool :=
  sample x t r i u 0 0 ^^ sample x t r i u 0 1 ^^ sample x t r i u 1 1

/-- At every scale, the first digit complements and its value
controls whether the next digit fires. These are actual raw sites
at the same phase of each sweep. -/
theorem carry (v : Rays x t r) (i u m : Nat) :
    let s := sample x t r i u
    s (m+1) 0=(!s m 0) ∧
    s (m+1) 1=(s m 1 ^^ (s m 0 ^^ bias x t r i u)) := by
  have flip (k : Nat) := v.invert i u k 0
  have next (k : Nat) := v.invert i u k 1
  refine ⟨flip m,?_⟩
  dsimp only
  induction m with
  | zero =>
    unfold bias
    exact (show ∀ a b c : Bool, c=(b ^^ (a ^^ (a ^^ b ^^ c))) by decide) _ _ _
  | succ m ih =>
    rw [show m+1+1=m+2^1 by omega,next,ih,flip]
    exact (show ∀ a b c : Bool, (!b)=((b ^^ (a ^^ c)) ^^ ((!a) ^^ c)) by decide) _ _ _

/-- Below the cut leave a common row. Choose the upper input
independently of the bit at the target. -/
def attach (base input : Row) (j : Int) (b : Bool) : Row := fun k =>
  if j<k then input k else if j=k then b else base k

theorem attach.response (base input : Row) (j : Int) (b : Bool) (t : Nat) :
    frame (attach base input j b) t j = (b ^^ (input j ^^ frame input t j)) := by
  have e (k : Int) (hi : j<k) : attach base input j b k=input k := if_pos hi
  by_cases eq : b=input j
  · have all (k : Int) (hi : j≤k) : attach base input j b k=input k := by
      by_cases same : k=j
      · subst k
        simp [attach,eq]
      exact e _ (by omega)
    rw [Ruler.same all t j (by omega),eq]
    cases input j <;> simp
  have q : Rightmost (attach base input j b) input j := ⟨by simpa [attach] using eq,e⟩
  exact (show ∀ a b c d : Bool, a≠b → c≠d → c=(a ^^ (b ^^ d)) by decide) _ _ _ _
    eq (Ruler.front q t).1

def input (x : Row) (t : Nat) (r : Nat → Int) (i u m : Nat) (b : Bool) :=
  attach (frame x u) (frame x (u+t*2^i*m)) (r (i+1)) b

/-- The input band strictly above the target can select either hold
or toggle for any chosen target bit. At m=0 and m=1, the two inputs
agree everywhere outside that finite band. -/
theorem controlled (v : Rays x t r) (i u m : Nat) (b : Bool) :
    let y := input x t r i u m b
    let k := r (i+1)
    (∀ j, j≤k ∨ r i<j → y j=input x t r i u 0 b j) ∧
    y k=b ∧ y (r i)=sample x t r i u m 0 ∧
    frame y (t*2^i) k=(b ^^ (y (r i) ^^ bias x t r i u)) := by
  have low := v.lower i
  have atI : input x t r i u m b (r i)=sample x t r i u m 0 := by
    simp [input,attach,low,sample]
  refine ⟨?_,by simp [input,attach],atI,?_⟩
  · intro j hj
    rcases hj with left|right
    · simp [input,attach,show ¬r (i+1)<j by omega]
    simp [input,attach,show r (i+1)<j by omega,v.right i u m right]
  rw [atI,input,attach.response,←add,show u+t*2^i*m+t*2^i=u+t*2^i*(m+1) by
    rw [Nat.mul_succ,Nat.add_assoc]]
  change (b ^^ (sample x t r i u m 1 ^^ sample x t r i u (m+1) 1))=_
  rw [(carry v i u m).2]
  exact (show ∀ a b c : Bool, (a ^^ (b ^^ (b ^^ c)))=(a ^^ c) by decide) _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
