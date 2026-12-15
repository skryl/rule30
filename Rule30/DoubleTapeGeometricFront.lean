import Rule30.DoubleTapeGeometricGate

/-! Align a geometric countdown with the physical signed arithmetic.
The count is stored by a single clear whose distance grows linearly
with the input. All samples through its arrival share one clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def count (n : Nat) := 64*n+2
def strike (m : Nat) := 129280*m+5910

def prepared (p u v : Bool) := frame (paired p false (!p) u v) 58
def loadCount (n : Nat) (p u v : Bool) :=
  clear (prepared p u v) (rightCell 201 (count n))

variable {x : Row} {p u v : Bool} {m n : Nat}

theorem prepared.edge (p u v : Bool) :
    Rightmost (shift (prepared p u v) 201) (stock 820) (-1) := by
  have d : Rightmost (paired p false (!p) u v) (stock 0) 200 := by
    constructor
    · cases p <;> cases u <;> cases v <;> decide
    intro j hj
    exact if_neg (by omega)
  have a := Ruler.front d 58
  rw [phase] at a
  have e (j : Int) : stock (0+58) (j+201)=stock 820 j := by
    rw [stock,stock]
    exact bit.same (by omega)
  constructor
  · rw [shift,←e]
    exact a.1
  intro j hj
  rw [shift,←e]
  exact a.2 _ (by omega)

private theorem markerLane (b : Nat) :
    Lane .right (clear (stock 820) (1684+1818*b)) 820 (1681+1818*b) := by
  refine ⟨?_,⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro i hi
    change i<5 at hi
    rw [clear,stock,bit.same (j:=90+i) (by omega)]
    simp only [show (1681:Int)+1818*b+i=1684+1818*b ↔ i=3 by omega]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide
  intro j hj
  rw [clear,if_neg (by omega),Bool.false_and,Bool.xor_false]

def Loaded (x : Row) (n : Nat) (p u v : Bool) :=
  Incoming x 201 (count n) ∧ ∀ j<201, x j=prepared p u v j

theorem loadCount.ready (n : Nat) (p u v : Bool) : Loaded (loadCount n p u v) n p u v := by
  have e := prepared.edge p u v
  refine ⟨⟨_,⟨?_,?_⟩,markerLane (count n)⟩,?_⟩
  · rw [shift,loadCount,clear,if_neg (by unfold rightCell;omega),
      clear,if_neg (by omega)]
    exact e.1
  · intro j hj
    have t := e.2 j hj
    rw [shift] at t
    rw [shift,loadCount,clear,clear,t]
    simp only [show j+201=rightCell 201 (count n) ↔ j=1684+1818*count n by
      unfold rightCell;omega]
  intro j hj
  exact if_neg (by unfold rightCell;omega)

theorem Loaded.shorten (h : Loaded x n p u v) (lt : m<n) :
    let j := rightCell 201 (count m)
    x j=true ∧ Loaded (clear x j) m p u v := by
  obtain ⟨e,t⟩ := h.1.shorten (r:=count m) (by unfold count;omega)
  refine ⟨e,t,?_⟩
  intro j hj
  rw [clear,if_neg (by unfold rightCell;omega)]
  exact h.2 _ hj

private theorem PreparedUpper (p u v : Bool) (t : Nat) :
    frame (prepared p u v) t 201=stock (820+t) 0 := by
  have e := Ruler.front (prepared.edge p u v) t
  rw [move,phase] at e
  exact e.2 0 (by decide)

private theorem prior201 (h : Loaded x n p u v) (le : m≤n) :
    frame x (strike m-1) 201=frame (prepared p u v) (strike m-1) 201 := by
  have d := h.1.step (count m) (by unfold count;omega)
  have e := (d.driver 1869 (Or.inl (by decide))).2
  rw [move,shift,frame] at e
  rw [PreparedUpper,frame,show strike m-1=2020*count m+1869 by unfold strike count;omega,
    run_add,show (201:Int)+↑(2020*count m+1869:Nat)=0+(201+2020*count m)+↑(1869:Nat) by omega,e]
  rw [stock,stock]
  exact bit.same (by omega)

theorem Loaded.before (h : Loaded x n p u v) (le : m≤n) (j : Int) (hj : j<200) :
    frame x (strike m) j=frame (prepared p u v) (strike m) j := by
  have prior (k : Int) (hk : k≤201) :
      frame x (strike m-1) k=frame (prepared p u v) (strike m-1) k := by
    by_cases e : k=201
    · subst k;exact prior201 h le
    exact h.1.sameLower (prepared.edge p u v) h.2 _ (by unfold strike count;omega) _ (by omega)
  rw [show strike m=strike m-1+1 by unfold strike;omega,add,add,tick,tick,
    prior j (by omega),prior (j+1) (by omega),prior (j+2) (by omega)]

private theorem upper203 (h : Loaded x n p u v) (le : m≤n) :
    frame x (strike m) 203=true := by
  obtain ⟨y,e,a⟩ := h.1
  have eq := (Ruler.front e (strike m)).2 2 (by decide)
  rw [move,shift,show (2:Int)+201=203 by decide] at eq
  rw [eq]
  have c := (a.right (202*count m+187)).1
  rw [show 10*(202*count m+187)=strike m by unfold strike count;omega] at c
  by_cases z : m=n
  · subst m
    have b := c.2.1.1 4 (by decide)
    rw [show (1681:Int)+1818*count n-9*↑(202*count n+187:Nat)+↑(4:Nat)=2 by omega] at b
    exact b.trans (by decide)
  rw [c.early _ (by unfold count;omega),stock,bit.same (j:=94) (by unfold strike;omega)]
  decide

theorem Loaded.front (h : Loaded x n p u v) (le : m≤n) :
    let y := frame x (strike m)
    y 200=true ∧ y 201=false ∧ y 202=decide (m≠n) ∧ y 203=true ∧
      frame x (strike m+1) 200=decide (m=n) := by
  have d := h.1.step (count m) (by unfold count;omega)
  obtain ⟨a,b,c,f⟩ := d.write
  have r (j : Int) (k : Nat) :
      frame x (2020*count m+k) j=run (run x (2020*count m)) k (j+2020*count m+k) := by
    rw [frame,run_add,show j+↑(2020*count m+k:Nat)=j+2020*count m+k by omega]
  have time : strike m=2020*count m+1870 := by unfold strike count;omega
  refine ⟨?_,?_,?_,upper203 h le,?_⟩
  · rw [time,r,show (200:Int)+2020*count m+↑(1870:Nat)=201+2020*count m+1869 by omega]
    exact a
  · rw [time,r]
    exact b
  · rw [time,r,show (202:Int)+2020*count m+↑(1870:Nat)=201+2020*count m+1871 by omega,
      c]
    exact decide_eq_decide.mpr (by unfold count;omega)
  rw [time,Nat.add_assoc,r,
    show (200:Int)+2020*count m+↑(1870+1:Nat)=201+2020*count m+1870 by omega,
    f]
  exact decide_eq_decide.mpr (by unfold count;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
