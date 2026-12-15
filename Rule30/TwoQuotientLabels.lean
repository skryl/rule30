import Rule30.TwoQuotientStep
import Rule30.TwoAssemble

/-!
A finite block per multiply/divide instruction. Only D remainder
states, D restoration credits and A successful credits are needed.
No label depends on the magnitude of the register.
-/
namespace Rule30.Two.Quotient
variable {Q : Type}

def block (p : Program Q) (q : Q) : List (Site Q) :=
  match p q with
  | none => [.read q 0]
  | some u =>
    [.save q,.take q false,.take q true] ++
    (List.range (u.d+1)).map (.read q) ++
    (List.range (u.d+1)).map (.pay q false) ++
    (List.range (u.a+1)).map (.pay q true)

def fits (p : Program Q) : Site Q → Prop
  | .read q r => match p q with
    | none => r=0
    | some u => r≤u.d
  | .save q | .take q _ => (p q).isSome
  | .pay q b i => ∃ u, p q=some u ∧ i≤u.rate b

theorem size (p : Program Q) (q : Q) :
    (block p q).length=match p q with
    | none => 1
    | some u => 3+2*(u.d+1)+(u.a+1) := by
  cases e : p q <;> simp [block,e]
  rw [Nat.two_mul,show (3:Nat)=1+1+1 from rfl]
  ac_rfl

theorem basic (p : Program Q) (q : Q) : fits p (.read q 0) := by
  simp only [fits]
  split <;> simp

theorem safe (p : Program Q) (q : Q) {j : Site Q} (h : j∈block p q) : fits p j := by
  unfold block at h
  cases e : p q with
  | none =>
    rw [e] at h
    simp only [List.mem_singleton] at h
    rw [h]
    exact basic _ _
  | some u =>
    rw [e] at h
    simp only [List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,
      or_false] at h
    rcases h with (((rfl|rfl|rfl)|⟨r,l,rfl⟩)|⟨r,l,rfl⟩)|⟨r,l,rfl⟩ <;>
      simp [fits,e,Order.rate] <;> omega

theorem contains {p : Program Q} {j : Site Q} (h : fits p j) : ∃ q, j∈block p q := by
  cases j with
  | read q r =>
    refine ⟨q,?_⟩
    cases e : p q <;> simp [fits,e,block] at h ⊢
    · exact h
    omega
  | save q =>
    refine ⟨q,?_⟩
    cases e : p q <;> simp [fits,e,block] at h ⊢
  | take q b =>
    refine ⟨q,?_⟩
    cases b <;> cases e : p q <;> simp [fits,e,block] at h ⊢
  | pay q b i =>
    obtain ⟨u,e,l⟩ := h
    exact ⟨q,by cases b <;> simp [block,e,Order.rate] at l ⊢ <;> omega⟩

theorem legal {p : Program Q} (c : Config (Site Q)) (h : fits p c.pc) :
    fits p (step (code p) c).pc := by
  obtain ⟨j,x,y⟩ := c
  change fits p j at h
  cases j with
  | save q => exact basic p q
  | take q b =>
    cases e : p q with
    | none => simp [fits,e] at h
    | some u =>
      simp only [step,code,e]
      split
      · exact basic _ _
      exact ⟨u,e,Nat.le_refl _⟩
  | pay q b i =>
    obtain ⟨u,e,l⟩ := h
    change fits p (credit q b i)
    cases i with
    | zero => simp [credit,fits,e]
    | succ i => exact ⟨u,e,by omega⟩
  | read q r =>
    cases e : p q with
    | none =>
      simp only [step,code,e]
      exact h
    | some u =>
      simp only [fits,e] at h
      simp only [step,code,e,scan]
      split
      · cases r with
        | zero => simp [fits,credit,e]
        | succ r =>
          change fits p (.pay q false r)
          exact ⟨u,e,by simp [Order.rate];omega⟩
      split <;> simp [fits,e] <;> omega

end Rule30.Two.Quotient
