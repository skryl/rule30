import Rule30.DoubleLiveRouteScale
import Rule30.DoubleLiveRouteWrite

/-!
A programmable qualification of the stationary alarm for any odd
fast rate. At each address the first bead holds an arbitrary pattern,
the second a dyadic veto. The operand repeats unchanged on every pass.
-/
namespace Rule30.Two.Scale.Stripes
open Double.Live

abbrev Pattern := Nat → Nat → Bool

def ruler (r : Nat) (mask : Pattern) (m : Nat) : Train := fun t =>
  let a := t/2
  let k := a/Halve.width (cap r m)
  let j := a%Halve.width (cap r m)
  if k≤(cap r m).log2 then
    if t%2=0 then mask k j else !decide (Val (j/stretch r m) k)
  else false

def operand (r m n : Nat) := Halve.data (cap r m) (size r m n)
def Ready (r : Nat) (mask : Pattern) (m n : Nat) (z : Row) :=
  Fits z (ruler r mask m) (operand r m n)

def slot (r m k j : Nat) := 2*Halve.point (cap r m) k j

variable {r : Nat} {mask : Pattern} {m n k j t : Nat} {b : Train} {z : Row}

theorem ruler_at (mask : Pattern) (a : j≤cap r m) (l : k≤(cap r m).log2) :
    ruler r mask m (slot r m k j)=mask k j ∧
    ruler r mask m (slot r m k j+1)=(!decide (Val (j/stretch r m) k)) := by
  let M := cap r m
  have f : Halve.point M k j/Halve.width M=k := by
    rw [Halve.point,Nat.mul_add_div (show 0<Halve.width M by unfold Halve.width;omega),
      Nat.div_eq_of_lt (show j<Halve.width M by unfold Halve.width M;omega),Nat.add_zero]
  have e : Halve.point M k j%Halve.width M=j := by
    rw [Halve.point,Nat.mul_add_mod,Nat.mod_eq_of_lt (show j<Halve.width M by
      unfold Halve.width M;omega)]
  unfold M at *
  simp [ruler,slot,f,e,l,show 2*Halve.point (cap r m) k j/2=Halve.point (cap r m) k j by omega,
    show (2*Halve.point (cap r m) k j+1)/2=Halve.point (cap r m) k j by omega]

def board (r : Nat) (mask : Pattern) (m n w : Nat) : Job where
  b := ruler r mask m
  c := operand r m n
  bound := Halve.size (cap r m)
  word := w
  stopB t a := by
    let M := cap r m
    have l : ¬t/2/Halve.width M≤M.log2 := by
      have u := (Nat.le_div_iff_mul_le (show 0<Halve.width M by unfold Halve.width;omega))
        |>.mpr (show (M.log2+1)*Halve.width M≤t/2 by
          rw [Nat.mul_comm];unfold Halve.size at a;unfold M;omega)
      omega
    unfold M at l
    simp [ruler,l]
  stopC := (Halve.ends _ _).2

private theorem boundary (h : n≤m) (a : operand r m n t=true) (d : operand r m n (t+1)=false) :
    ∃ k, k≤(cap r m).log2 ∧ t=slot r m k (size r m n) := by
  let M := cap r m
  obtain ⟨k,j,l,e⟩ : ∃ k j, j≤M ∧ t/2=Halve.point M k j := by
    refine ⟨t/2/Halve.width M,t/2%Halve.width M,?_,?_⟩
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (show 0<Halve.width M by unfold Halve.width;omega))
    rw [Halve.point,Nat.div_add_mod]
  have lim : k≤M.log2 := by
    have u : t/2/Halve.width M=k := by
      rw [e,Halve.point,Nat.mul_add_div (show 0<Halve.width M by unfold Halve.width;omega),
        Nat.div_eq_of_lt (show j<Halve.width M by unfold Halve.width;omega),Nat.add_zero]
    rw [← u]
    exact (of_decide_eq_true a).1
  unfold M at *
  obtain ⟨p,q⟩ := Halve.data_at _ (size r m n) _ _ l lim
  unfold operand at *
  by_cases f : t%2=0
  · rw [show t=2*Halve.point (cap r m) k j by omega,p,decide_eq_true_eq] at a
    rw [show t=2*Halve.point (cap r m) k j by omega,q,decide_eq_false_iff_not] at d
    exact ⟨k,lim,by rw [slot,show size r m n=j by omega];omega⟩
  rw [show t=2*Halve.point (cap r m) k j+1 by omega,q,decide_eq_true_eq] at a
  have u : j+1≤cap r m := Nat.le_trans a (fits r h)
  rw [show t+1=2*Halve.point (cap r m) k (j+1) by unfold Halve.point at *;omega,
    (Halve.data_at _ _ _ _ u lim).1,decide_eq_false_iff_not] at d
  omega

/-- Even an arbitrary replacement of every stripe bit can only enable
an alarm at the unique dyadic contact of this input. -/
def Veto (r m : Nat) (b : Train) :=
  ∀ k j, j≤cap r m → k≤(cap r m).log2 →
    b (slot r m k j+1)=(!decide (Val (j/stretch r m) k))

theorem qualified (a : Fits z b (operand r m n)) (v : Veto r m b) (h : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ b (slot r m k (size r m n))=true ∧ t=endTick r m n k+59 := by
  rw [Halve.alarm,a.event]
  have l := fits r h
  constructor
  · rintro ⟨s,rfl,p,q,u,w⟩
    obtain ⟨k,d,rfl⟩ := boundary h q w
    rw [v k _ l d,size,Nat.mul_div_cancel_left _ (long _ _)] at u
    exact ⟨k,by simpa using u,p,by unfold endTick Halve.tick slot;omega⟩
  rintro ⟨k,e,g,rfl⟩
  have d := Nat.le_trans (e.limit h) (logs r m)
  refine ⟨_,by unfold endTick Halve.tick;exact
    (show 128*Halve.point (cap r m) k (size r m n)+59=64*slot r m k (size r m n)+59 by
      unfold slot;omega),g,?_,?_,?_⟩
  · rw [operand,slot,(Halve.data_at _ _ _ _ l d).1];exact decide_eq_true (Nat.le_refl _)
  · rw [v _ _ l d,size,Nat.mul_div_cancel_left _ (long _ _),decide_eq_true e];rfl
  rw [operand,slot,(Halve.data_at _ _ _ _ l d).2];exact decide_eq_false (Nat.lt_irrefl _)

theorem Ready.event (a : Ready r mask m n z) (h : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ mask k (size r m n)=true ∧ t=endTick r m n k+59 := by
  rw [qualified a (fun _ _ j k => (ruler_at mask j k).2) h]
  apply exists_congr
  intro k
  by_cases e : Val n k
  · rw [(ruler_at mask (fits r h) (Nat.le_trans (e.limit h) (logs r m))).1]
  simp only [e,false_and]

theorem Ready.tap (a : Ready r mask m n z) (u : j≤cap r m) (l : k≤m.log2) :
    run z (Halve.tick (cap r m) k j+58) 1=mask k j := by
  have e : Halve.tick (cap r m) k j=64*slot r m k j := by unfold Halve.tick slot;omega
  rw [e,Route.first a,(ruler_at mask u (Nat.le_trans l (logs r m))).1]

def positive (z : Row) := z (-123) ^^ (z (-57) || !z (-121))

theorem Ready.read (a : Ready r mask m n z) (h : n≤m) (u : j≤size r m n) (l : k≤m.log2) :
    positive (run z (Halve.tick (cap r m) k j))=decide (j<size r m n) := by
  have s : Halve.tick (cap r m) k j=64*slot r m k j := by unfold Halve.tick slot;omega
  have y := Route.raw (Fits.after a (slot r m k j))
  obtain ⟨d,e⟩ := Halve.data_at _ (size r m n) k j
    (Nat.le_trans u (fits r h)) (Nat.le_trans l (logs r m))
  rw [positive,s,y.1,y.2.2.1,y.2.2.2.1]
  simp only [drop,Nat.add_zero,operand,slot,d,e,decide_eq_true u]
  cases ruler r mask m (2*Halve.point (cap r m) k j) <;>
    cases ruler r mask m (2*Halve.point (cap r m) k j+1) <;>
    cases decide (j<size r m n) <;> rfl

/-- Only site one is changed, at the actual terminal test. In either
direction there is no later false alarm. -/
theorem Ready.steer (a : Ready r mask m n z) (h : n≤m) (v : Val n k) (u : Bool) (t : Nat) :
    Halve.alarm.fires (run (Route.write (run z (endTick r m n k+58)) u) t) ↔
      t=1 ∧ u=true := by
  let i := slot r m k (size r m n)
  let b : Train := fun j => if j=i then u else ruler r mask m j
  let w : Row := fun j => if j≤0 then seed b (operand r m n) 0 j else z j
  have a' : Fits w b (operand r m n) := by
    intro j
    rw [show w (-↑j)=seed b (operand r m n) 0 (-↑j) by simp [w]]
    exact fits_seed _ _ _ j
  have ext : ∀ j>0, z j=w j := by intro j l;simp [w,(show ¬ j≤0 by omega)]
  have g : ∀ j, j≠i → ruler r mask m j=b j := by intro j l;simp [b,l]
  have e := Route.write_eq a a' ext g
  rw [show b i=u by simp [b],show 64*i=endTick r m n k by
    unfold i endTick Halve.tick slot;omega] at e
  have veto : Veto r m b := by
    intro j x l c
    rw [show b (slot r m j x+1)=ruler r mask m (slot r m j x+1) by
      exact if_neg (by unfold i slot;omega)]
    exact (ruler_at _ l c).2
  rw [e,← run_add,qualified a' veto h]
  constructor
  · rintro ⟨j,s,f,d⟩
    rw [s.unique v] at f d
    exact ⟨by omega,by simpa [b,i] using f⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨k,v,by simp [b,i],rfl⟩


end Rule30.Two.Scale.Stripes
