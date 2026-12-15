import Rule30.DoubleTapeGappedGate

/-! A countdown sampled precisely at its interaction with ray 200.
The lower cells through 199 follow the uninterrupted orbit until
the pulse, regardless of material above the moving endpoint. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

dispatchCutCertificate lastTen 2260 838860 0 1 0 12 10 80 10 0 1 0 60 16

def Endpoint (x : Row) (n : Nat) :=
  ∃ y, Rightmost x y 200 ∧ Lane .right y 1928 (199+1818*n)

variable {x y : Row} {n m : Nat}

theorem Endpoint.step (h : Endpoint x n) (le : m≤n) :
    Endpoint (frame x (2020*m)) (n-m) := by
  obtain ⟨y,e,l⟩ := h
  have r := (l.right (202*m)).1
  rw [show 10*(202*m)=2020*m by omega,
    show (199:Int)+1818*n-9*↑(202*m:Nat)=199+1818*↑(n-m:Nat) by omega] at r
  refine ⟨_,Ruler.front e _,?_,r.2.1,?_⟩
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  intro j hj
  rw [r.early _ hj,stock,stock,bit.same (j:=95+j+11*↑(1928:Nat)) (by omega),
    Bool.false_and,Bool.xor_false]

theorem Endpoint.bits (h : Endpoint x n) :
    x 200=true ∧ x 201=false ∧ x 202=(!decide (n=0)) ∧ x 203=true := by
  obtain ⟨y,e,l⟩ := h
  have data : y 200=false ∧ y 201=false ∧ y 202=(!decide (n=0)) ∧ y 203=true := by
    by_cases z : n=0
    · subst n
      exact ⟨(l.2.1.1 1 (by decide)).trans (by decide),
        (l.2.1.1 2 (by decide)).trans (by decide),
        (l.2.1.1 3 (by decide)).trans (by decide),
        (l.2.1.1 4 (by decide)).trans (by decide)⟩
    rw [l.early 200 (by omega),l.early 201 (by omega),l.early 202 (by omega),
      l.early 203 (by omega),decide_eq_false z]
    decide
  rw [e.2 201 (by decide),e.2 202 (by decide),e.2 203 (by decide)]
  exact ⟨(show ∀ a b : Bool, a≠b → b=false → a=true by decide) _ _ e.1 data.1,data.2⟩

private theorem finalTen (h : Lane .right y (1928+(2020*n-10)) 208)
    (t : Nat) (lt : t<10) (pos : 0<n) :
    frame y t 201=stock (1928+(2020*n-10)+t) 201 := by
  have e := Leg.entry (l:=.stayRight) h
  change Mark Form.right.group 14 9043 y 199 at e
  have f : Mark lastTen_q0 12 lastTen_word y 201 := by
    refine ⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩
    intro i hi
    have p := e.1 (2+i) (by omega)
    rw [show (199:Int)+↑(2+i:Nat)=201+↑i by omega,←Nat.testBit_shiftRight] at p
    exact p
  have v := (lastTen _ _ f).2 t lt 0 (by decide)
  have proof (i : Fin 10) :
      (lastTen_drive >>> (2*i.val)).testBit 0=stock (1918+i.val) 201 := by
    decide +revert +kernel
  refine (v.trans (proof ⟨t,lt⟩)).trans ?_
  change stock (1918+t) 201=_
  rw [stock,stock]
  exact bit.same (by omega)

private theorem column201 (h : Lane .right y 1928 (199+1818*n))
    (t : Nat) (lt : t<2020*n) : frame y t 201=stock (1928+t) 201 := by
  obtain ⟨a,b⟩ := h.right (202*n-1)
  rw [show 10*(202*n-1)=2020*n-10 by omega,
    show (199:Int)+1818*n-9*↑(202*n-1:Nat)=208 by omega] at a b
  by_cases early : t<2020*n-10
  · exact b _ early _ (by decide)
  have e := finalTen a (t-(2020*n-10)) (by omega) (by omega)
  rwa [←add,show 2020*n-10+(t-(2020*n-10))=t by omega,
    show 1928+(2020*n-10)+(t-(2020*n-10))=1928+t by omega] at e

theorem Endpoint.wall (h : Endpoint x n) (t : Nat) (lt : t<2020*n) :
    frame x t 200=(!stock (1928+t) 200) ∧ frame x t 201=stock (1928+t) 201 := by
  obtain ⟨y,e,l⟩ := h
  have first : frame y t 200=stock (1928+t) 200 :=
    (l.right (202*n)).2 t (by omega) _ (by omega)
  have f := Ruler.front e t
  exact ⟨(show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ (by rw [←first];exact f.1),
    (f.2 _ (by decide)).trans (column201 l t lt)⟩

theorem Endpoint.same (h : Endpoint x n) (r : Rightmost y (stock 1928) 200)
    (initial : ∀ j, 180≤j → j<200 → x j=y j) (t : Nat) (le : t≤2020*n) :
    ∀ j, 180≤j → j<200 → frame x t j=frame y t j := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact initial
  | succ t ih =>
    obtain ⟨a,b⟩ := h.wall t (by omega)
    have w := Ruler.front r t
    rw [phase] at w
    have all (k : Int) (lo : 180≤k) (hi : k≤201) : frame x t k=frame y t k := by
      by_cases e : k=201
      · subst k;exact b.trans (w.2 _ (by decide)).symm
      by_cases e : k=200
      · subst k
        exact a.trans ((show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ w.1).symm
      exact ih (by omega) k lo (by omega)
    intro j lo hi
    rw [add,add,tick,tick,all j lo (by omega),all (j+1) (by omega) (by omega),
      all (j+2) (by omega) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
