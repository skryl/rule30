import Rule30.QuickStopApertureRead

/-! There are only 111 admissible visible strings of seven commands
in the overapproximation. Distinct colors of the same word are merged. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

def trace (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 16*trace s j + simple (s j)

variable {x : Row} {s z : Nat → Nat} {k m n : Nat}

theorem Language.lt (h : Language x k n s) (l : m≤n) : simple (s m)<11 := by
  have v := (h.1 m l).1
  unfold simple;split <;> omega

theorem Language.last (h : Language x k n s) (l : m≤n) :
    trace s (m+1)%16=simple (s m) := by
  have v := h.lt l
  rw [trace];omega

theorem Language.pair (h : Language x k n s) (l : m<n) :
    arc (simple (s m)) (simple (s (m+1)))=true :=
  Aperture.pair ⟨_,(h.1 m (by omega)).1⟩ ⟨_,(h.1 (m+1) l).1⟩ (h.2 m l)

theorem Language.triple (h : Language x k n s) (l : m+2≤n)
    (e : trace s (m+2)%256=153) : simple (s (m+2))≠0 := by
  have d := h.last (m:=m) (by omega)
  have v := h.lt (m:=m+1) (by omega)
  rw [trace] at e
  exact Aperture.triple ⟨_,(h.1 m (by omega)).1⟩ ⟨_,(h.1 (m+1) (by omega)).1⟩
    ⟨_,(h.1 (m+2) l).1⟩ (h.2 m (by omega)) (h.2 (m+1) l) (by dsimp;omega) (by dsimp;omega)

theorem Language.bounded (h : Language x k 6 s) (l : m≤7) :
    ∃ i,i<size m ∧ get m i=trace s m := by
  induction m with
  | zero => exact ⟨0,by decide,rfl⟩
  | succ m ih =>
    obtain ⟨i,v,r⟩ := ih (by omega)
    have e := add ⟨m,l⟩ ⟨i,v⟩ ⟨simple (s m),h.lt (by omega)⟩
    dsimp only [Add] at e
    rw [r] at e
    have a (p : 0<m) : arc (trace s m%16) (simple (s m))=true := by
      obtain ⟨j,rfl⟩ : ∃ j,m=j+1 := ⟨m-1,by omega⟩
      rw [h.last (by omega)]
      exact h.pair (by omega)
    have b (p : 1<m) : trace s m%256=153 → simple (s m)≠0 := by
      obtain ⟨j,rfl⟩ : ∃ j,m=j+2 := ⟨m-2,by omega⟩
      exact h.triple (by omega)
    exact ⟨_,e a b⟩

theorem same {y : Row} {u : Nat} (h : Language x k 6 s) (g : Language y u 6 z)
    (l : m≤7) (e : trace s m=trace z m) :
    ∀ j<m,seen x (k+j)=seen y (u+j) := by
  induction m with
  | zero => intro j v;omega
  | succ m ih =>
    have a := h.lt (m:=m) (by omega)
    have b := g.lt (m:=m) (by omega)
    rw [trace,trace] at e
    intro j v
    by_cases w : j=m
    · subst j
      rw [(h.1 m (by omega)).2,(g.1 m (by omega)).2,show simple (s m)=simple (z m) by omega]
    exact ih (by omega) (by omega) j (by omega)

end Rule30.Quick.Stop.Free.Port.Aperture
