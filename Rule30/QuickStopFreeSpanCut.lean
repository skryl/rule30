import Rule30.QuickStopFreeSpan

/-! Compile only the input cells through the leading signal’s light cone. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

def take (x : Row) (n : Nat) : List Bool :=
  List.ofFn fun i : Fin n => seed.testBit (20+i.val) ^^ x (21+↑i.val)

theorem length (x : Row) (n : Nat) : (take x n).length=n :=
  List.length_ofFn

theorem common (a : Primed x) (b : Primed y) : Prefix x y 0 := by
  intro i u
  by_cases m : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [a.1,b.1]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑j := ⟨i.toNat,by omega⟩
  have e := congrArg (fun z : Nat => z.testBit j) (a.2.trans b.2.symm)
  dsimp only at e
  rw [←Agree.truncate _ _ _ (by omega),←Agree.truncate _ _ _ (by omega),
    low_bit _ (by omega),low_bit _ (by omega),move,move,
    show (1:Int)+↑j-1=↑j by omega] at e
  exact e

theorem copy (a : Primed x) (n : Nat) : Prefix x (code.row (take x n)) n := by
  intro i u
  by_cases m : i<21
  · exact common a (ready _) _ (by omega)
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=21+↑j := ⟨(i-21).toNat,by omega⟩
  have b : j<n := by omega
  rw [literal]
  simp [take,List.getElem?_eq_getElem,b]

def extract (x : Row) (k j n : Nat) := take (run x (11*(k-j))) n

theorem Fast.compile (h : Fast x k) (e : j≤k) (l : radius j≤n) :
    Fast (code.row (extract x k j n)) j :=
  (h.advance e).retain (ready _) (copy (h.advance e).1 n) l

theorem finiteTest (k : Nat) :
    (∃x,Fast x k) ↔ ∃w : List Bool,w.length=radius k ∧ Fast (code.row w) k := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,length _ _,h.compile (Nat.le_refl _) (Nat.le_refl _)⟩
  rintro ⟨w,_,h⟩
  exact ⟨_,h⟩

theorem noGaps (l : j≤k) (h : ∃x,Fast x k) : ∃x,Fast x j := by
  obtain ⟨x,g⟩ := h
  exact ⟨_,g.advance l⟩

end Rule30.Quick.Stop.Free.Port.Span
