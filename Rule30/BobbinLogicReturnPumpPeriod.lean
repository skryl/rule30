import Rule30.BobbinLogicReturnPumpCFG

/-! One common eventual period works over every fixed suffix of a
context-free language. The starting threshold can depend on the
suffix. A uniform period survives finite Boolean operations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

private def product : Nat → Nat
  | 0 => 1
  | n+1 => product n * (n+1)

private theorem positive (n : Nat) : 0<product n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private theorem divides {d : Nat} (a : 0<d) {n : Nat} (h : d≤n) : ∃k, d*k=product n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [product]
    by_cases e : d=n+1
    · exact ⟨product n,by rw [e,Nat.mul_comm]⟩
    obtain ⟨u,p⟩ := ih (by omega)
    exact ⟨u*(n+1),by rw [←Nat.mul_assoc,p]⟩

def copies (n : Nat) (w : Word) := piece 0 (35*n) ++ w
def Stable (p : Nat) (L : Word → Prop) := ∀w, ∃m, ∀n, m≤n →
  (L (copies n w) ↔ L (copies (n+p) w))

variable {p m : Nat} {f : Nat → Prop}

private theorem forward (h : ∀n, m≤n → f n → f (n+p)) {i : Nat} (b : m≤i)
    (a : f i) (k : Nat) : f (i+p*k) := by
  induction k with
  | zero => simpa using a
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc];exact h _ (by omega) ih

private theorem across (h : ∀n, m≤n → f n → f (n+p)) {i n : Nat}
    (b : m≤i) (a : f i) (l : i≤n) (e : n%p=i%p) : f n := by
  have j : n=i+p*(n/p-i/p) := by
    have := Nat.div_add_mod i p
    have := Nat.div_add_mod n p
    rw [Nat.mul_sub]
    omega
  rw [j]
  exact forward h b a _

/-- On each residue class the forward implication makes membership
eventually constant. Only finitely many classes are involved. -/
private theorem settle (h : ∀n, m≤n → f n → f (n+p)) (a : 0<p) :
    ∃k, ∀n, k≤n → (f n ↔ f (n+p)) := by
  suffices ∀r, ∃k, ∀n, k≤n → n%p<r → (f n ↔ f (n+p)) by
    obtain ⟨k,z⟩ := this p
    exact ⟨k,fun n l => z n l (Nat.mod_lt _ a)⟩
  intro r
  induction r with
  | zero => exact ⟨0,fun _ _ l => False.elim (by omega)⟩
  | succ r ih =>
    obtain ⟨k,z⟩ := ih
    by_cases seen : ∃i, m≤i ∧ i%p=r ∧ f i
    · obtain ⟨i,t,e,b⟩ := seen
      refine ⟨max k i,?_⟩
      intro n l y
      by_cases s : n%p<r
      · exact z n (by omega) s
      exact ⟨h n (by omega),fun _ => across h t b (by omega) (by omega)⟩
    refine ⟨max k m,?_⟩
    intro n l y
    by_cases s : n%p<r
    · exact z n (by omega) s
    refine ⟨h n (by omega),fun b => False.elim (seen ⟨n+p,by omega,?_,b⟩)⟩
    rw [Nat.add_mod_right]
    omega

theorem stable {L : Word → Prop} (h : ContextFree L) :
    ∃p, 0<p ∧ Stable p L := by
  obtain ⟨q,g,e⟩ := h
  refine ⟨product (capacity q),positive _,?_⟩
  intro w
  apply settle (m:=threshold q w.length+1) (f:=fun n => L (copies n w)) _ (positive _)
  intro n t v
  have a : ∀k, n≤k → copies k w≠[] := by
    intro k z u
    have j := congrArg List.length u
    rw [copies,List.length_append,length,List.length_nil] at j
    omega
  let x : Node q := ⟨g.root,0,35*n,w⟩
  have y : Covers g x 0 := (e _ (a _ (Nat.le_refl _))).mpr v
  have r : threshold q x.tail.length<x.span := by change threshold q w.length<35*n;omega
  obtain ⟨d,p,b,l⟩ := pump y r
  obtain ⟨k,z⟩ := divides p b
  apply (e _ (a _ (Nat.le_add_right _ _))).mp
  rw [copies,Nat.mul_add,←z]
  exact l k

theorem Stable.times {L : Word → Prop} (h : Stable p L) (r : Nat) : Stable (p*r) L := by
  intro w
  obtain ⟨k,z⟩ := h w
  refine ⟨k,?_⟩
  intro n l
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (z _ (by omega))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
