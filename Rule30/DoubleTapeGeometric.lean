import Rule30.DoubleTapeGeometricFront

/-! An unbounded geometric counter controls the signed update of an
independent raw register. Positive samples preserve that register.
The first zero performs a genuine increment or decrement modulo four. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

variable {x : Row} {p u v : Bool} {m n : Nat}

theorem Pair.rounds (h : Pair x p false (!p) u v) (m : Nat) :
    Pair (cycle x (8*m)) p false (!p) u v := by
  induction m with
  | zero => rw [Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin];exact h
  | succ m ih => rw [Nat.mul_succ,cycle.plus];exact ih.eight.1

theorem prepared.round (p u v : Bool) (m t : Nat) :
    frame (prepared p u v) (129280*m+t)=
      frame (cycle (paired p false (!p) u v) (8*m)) (58+t) := by
  rw [prepared,cycle,←add,←add,show 58+(129280*m+t)=16160*(8*m)+(58+t) by omega]

theorem prepared.returns (p u v : Bool) (m : Nat) (j : Int) (lo : 184≤j) :
    frame (prepared p u v) (129280*m) j=prepared p u v j := by
  have a := paired.install p false (!p) u v
  have b := a.rounds m
  have same (k : Int) (hk : 184≤k) :
      cycle (paired p false (!p) u v) (8*m) k=paired p false (!p) u v k := by
    by_cases high : 201≤k
    · exact (b.2.2 _ high).trans (a.2.2 _ high).symm
    let i := (k-184).toNat
    rw [show k=(201:Int)-↑(17:Nat)+i by unfold i;omega]
    exact (b.2.1 i (by unfold i;omega)).trans (a.2.1 i (by unfold i;omega)).symm
  have eq := prepared.round p u v m 0
  rw [Nat.add_zero,Nat.add_zero] at eq
  rw [eq]
  exact Ruler.same same 58 _ lo

theorem Loaded.opening (h : Loaded x n p u v) (le : m≤n) :
    second (frame x (129280*m+24))=rawPair u v := by
  have same (j : Int) (hj : j<201) :=
    h.1.sameLower (prepared.edge p u v) h.2 (129280*m+24)
      (by unfold count;omega) j hj
  rw [second,same 185 (by decide),same 184 (by decide),prepared.round]
  exact ((paired.install p false (!p) u v).rounds m).prepare.1

theorem Loaded.interface (h : Loaded x n p u v) (le : m≤n) :
    Fits (frame x (strike m)) 184 20 (gateWord p u v (decide (m=n))) := by
  have low (q r s z : Bool) (i : Fin 16) :
      (preWord q r s).testBit i.val=(gateWord q r s z).testBit i.val := by
    decide +revert +kernel
  have top (q r s z : Bool) :
      (gateWord q r s z).testBit 16=true ∧ (gateWord q r s z).testBit 17=false ∧
      (gateWord q r s z).testBit 18=(!z) ∧ (gateWord q r s z).testBit 19=true := by
    decide +revert +kernel
  intro i hi
  by_cases small : i<16
  · rw [h.before le _ (by omega),strike,prepared.round]
    have e := ((paired.install p false (!p) u v).rounds m).prepare.2
    exact (e i (by omega)).trans (low _ _ _ _ ⟨i,small⟩)
  obtain ⟨a,b,c,d,_⟩ := h.front le
  obtain ⟨f,g,j,k⟩ := top p u v (decide (m=n))
  rcases (show i=16 ∨ i=17 ∨ i=18 ∨ i=19 by omega) with rfl|rfl|rfl|rfl
  · exact a.trans f.symm
  · exact b.trans g.symm
  · exact c.trans ((show decide (m≠n)=(!decide (m=n)) by simp).trans j.symm)
  exact d.trans k.symm

/-- At one fixed cadence, compare the actual opening and closing B
cells to the single raw zero flag of the geometric input. -/
theorem Loaded.command (h : Loaded x n p u v) (le : m≤n) :
    let t := 129280*m
    let hit := frame x (t+5911) 200
    let old := second (frame x (t+24))
    let new := second (frame x (t+5922))
    old=rawPair u v ∧ hit=decide (m=n) ∧ new=(old+change p hit)%4 := by
  have a := h.opening le
  have b : frame x (129280*m+5911) 200=decide (m=n) := by
    rw [show 129280*m+5911=strike m+1 by unfold strike;omega]
    exact (h.front le).2.2.2.2
  have c := gateRead (h.interface le)
  rw [←add,show strike m+12=129280*m+5922 by unfold strike;omega] at c
  exact ⟨a,b,c.trans (by rw [a,b])⟩

/-- The geometric endpoint is the only site changed when a positive
input is shortened to any smaller value. The program and the B
operand are unconstrained by the endpoint distance. -/
theorem shorten (m n : Nat) (lt : m<n) (p u v : Bool) :
    let x := loadCount n p u v
    let j := rightCell 201 (count m)
    let y := clear x j
    let t := 129280*m
    x j=true ∧ y j=false ∧
    (∀ i≠j, y i=x i) ∧
    (∀ s<strike m, ∀ i<201, frame x s i=frame y s i) ∧
    frame x (t+5911) 200=false ∧ frame y (t+5911) 200=true ∧
    second (frame x (t+5922))=rawPair u v ∧
    second (frame y (t+5922))=(rawPair u v+if p then 1 else 3)%4 := by
  have h := loadCount.ready n p u v
  obtain ⟨a,g⟩ := h.shorten lt
  obtain ⟨b,c,d⟩ := h.command (Nat.le_of_lt lt)
  obtain ⟨e,f,i⟩ := g.command (Nat.le_refl m)
  rw [decide_eq_false (by omega : m≠n)] at c
  rw [decide_eq_true rfl] at f
  rw [b,c] at d
  rw [e,f] at i
  refine ⟨a,if_pos rfl,fun _ ne => if_neg ne,?_,c,f,d.trans ?_,i⟩
  · intro t ht j hj
    have bound : t<2020*count m+1870 := by unfold strike at ht;unfold count;omega
    exact (h.1.sameLower (prepared.edge p u v) h.2 t (by unfold count at *;omega) j hj).trans
      (g.1.sameLower (prepared.edge p u v) g.2 t bound j hj).symm
  cases u <;> cases v <;> cases p <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
