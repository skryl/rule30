import Rule30.DoubleTapeFire

/-! A single edited stock site suffices to activate every digit.
Before the trigger reaches the probe, the whole lower half agrees with
stock. Subsequent differences at the carry taps have exact delays.
For any finite horizon the control can itself be a larger countdown. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler
open Transit.Front (Rays)

def marker (b : Nat) := clear (stock 0) (leftCell (9*b))

theorem marker.bank (b : Nat) : Bank (marker b) (9*b) :=
  Bank.install (fun _ _ => rfl)

theorem marker.edge (b : Nat) : Rightmost (marker b) (stock 0) (leftCell (9*b)) := by
  constructor
  · rw [marker,clear,if_pos rfl,stock,bit.same (j:=93) (by unfold leftCell;omega)]
    decide
  intro j hj
  exact if_neg (by omega)

private theorem fixed (m : Nat) : frame (stock 0) (2020*m)=stock 0 := by
  rw [phase]
  funext j
  unfold stock
  exact bit.same (by omega)

theorem marker.returned (b : Nat) : Returns (marker b) (leftCell (9*b)) 2020 := by
  have e := Ruler.front (marker.edge b) (2020*1)
  rw [fixed] at e
  intro j hj
  by_cases eq : j=leftCell (9*b)
  · subst j
    exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _
      e.1 (marker.edge b).1
  exact (e.2 _ (by omega)).trans ((marker.edge b).2 _ (by omega)).symm

theorem marker.low (b i : Nat) (j : Int) (lo : j<200+1818*(b:Int)-1818*i) :
    frame (marker b) (2020*i) j=stock 0 j := by
  rw [frame,((marker.bank b).grow i).gap.1 _ (by unfold leftCell;omega),stock,stock]
  exact bit.same (by omega)

theorem marker.read (b i : Nat) (hi : i≤b) :
    frame (marker b) (2020*i) 200=decide (i<b) ∧
    frame (marker b) (2020*i+1) 198=decide (i<b) := by
  have flag : frame (marker b) (2020*i) 200=decide (i<b) := by
    by_cases eq : i=b
    · subst i
      rw [frame,show (200:Int)+↑(2020*b:Nat)=leftCell (9*b+b) by unfold leftCell;omega,
        ((marker.bank b).grow b).gap.2,decide_eq_false (by omega)]
    rw [marker.low _ _ _ (by omega),decide_eq_true (by omega)]
    decide
  refine ⟨flag,?_⟩
  rw [add,tick,show (198:Int)+1=199 by decide,show (198:Int)+2=200 by decide,
    marker.low _ _ _ (by omega),marker.low _ _ _ (by omega),flag,
    show stock 0 198=false by decide,show stock 0 199=false by decide]
  simp

/-- Both observations start from a single fixed site change. Every
sufficiently deep tap differs from the no-arrival control at exactly
the indicated odd multiples of its half-period after the zero. -/
theorem trigger (b : Nat) :
    ∃ r, Rays (marker b) 2020 r ∧
      (∀ i≤b, frame (marker b) (2020*i) 200=decide (i<b)) ∧
      (∀ j<200, frame (marker b) (2020*b) j=stock 0 j) ∧
      ∀ k : Nat, 1818*b≤k → r k<200 ∧
        ∀ l : Nat, frame (marker b) (2020*(b+2^k*l)) (r k) =
          (frame (stock 0) (2020*(b+2^k*l)) (r k) ^^ decide (l%2=1)) := by
  obtain ⟨r,v,h⟩ := carryRays (marker.bank b) (marker.returned b) (t:=1) (by decide)
  refine ⟨r,v,fun i hi => (marker.read b i hi).1,
    fun j hj => marker.low _ _ _ (by omega),?_⟩
  intro k le
  have lo : r k<200 := by
    have lk := v.upper k
    have e := (h 0).2
    unfold leftCell at e
    omega
  refine ⟨lo,?_⟩
  intro l
  rw [fixed]
  induction l with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,marker.low _ _ _ (by omega)]
    simp
  | succ l ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.mul_add _ (b+2^k*l),v.flip,ih]
    by_cases odd : l%2=1
    · simp [odd,show (l+1)%2≠1 by omega]
    simp [odd,show (l+1)%2=1 by omega]

def remote (b horizon : Nat) := 3*(b+horizon)+1

/-- A single earlier endpoint distinguishes two finite inputs.
The unedited larger count still reports positive while the edited
count reaches zero and writes. Every lower observation in this
horizon reproduces the exact marker-versus-stock comparison. -/
theorem finiteTrigger (b horizon : Nat) :
    let y := marker (remote b horizon)
    let x := clear y (leftCell (9*b))
    y (leftCell (9*b))=true ∧ Bank x (9*b) ∧
    frame y (2020*b+1) 198=true ∧ frame x (2020*b+1) 198=false ∧
    ∀ t≤2020*(b+horizon)+1, ∀ j≤200,
      frame x t j=frame (marker b) t j ∧ frame y t j=frame (stock 0) t j := by
  have h (k : Int) (hi : k<leftCell (9*remote b horizon)) :
      marker (remote b horizon) k=stock 0 k := if_neg (by omega)
  have e (t : Nat) (ht : t≤2020*(b+horizon)+1) (j : Int) (hj : j≤200) :
      frame (clear (marker (remote b horizon)) (leftCell (9*b))) t j=frame (marker b) t j ∧
      frame (marker (remote b horizon)) t j=frame (stock 0) t j := by
    constructor
    · apply light_cone
      intro k _ high
      rw [clear,h _ (by unfold leftCell remote;omega),marker,clear]
    exact light_cone (fun k _ high => h _ (by unfold leftCell remote;omega))
  refine ⟨?_,Bank.install (fun j hj => h _ (by unfold leftCell remote at *;omega)),
    ?_,?_,e⟩
  · rw [h _ (by unfold leftCell remote;omega),stock,bit.same (j:=93) (by unfold leftCell;omega)]
    decide
  · exact (marker.read _ _ (by unfold remote;omega)).2.trans
      (decide_eq_true (by unfold remote;omega))
  exact (e _ (by omega) _ (by omega)).1.trans
    ((marker.read _ _ (by omega)).2.trans (decide_eq_false (by omega)))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
