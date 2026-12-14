import Rule30.FrontGuard

/-!
Check a finite sequence of continuation constraints. The reference
row is simulated only from a left boundary up. Every constrained
second row may be completely arbitrary beyond its short prefix.
-/
namespace Rule30.Rotor.Front
open Ruler

def Packed (x : Row) (b : Int) (w : Nat) := ∀ i : Nat, x (b+i)=w.testBit i

def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => evolve (E w) n

def line (p : Nat) := 2312-81*p/65

def Route (s t : Class) (p w k n l : Nat) : Prop :=

  ∀ (b : Int) (x y : Row), Packed x b w → Bond s x y (b+k) →
    Bond t (frame x n) (frame y n) (b+l) ∧
    (∀ h<n, ∀ j<b+↑(line (p+h)), frame x h j=frame y h j)

structure Point where
  move : Plan
  dst : Class

def verify (t : Class) (l : Nat) (s : Class) (offset w k : Nat) : List Point → Bool
  | [] => decide (s=t ∧ k=l)
  | p::ps =>
    decide (line offset≤k ∧ 2≤k ∧ p.move.input=((w >>> (k-2)) &&& 3) ∧ Valid s p.dst p.move)
    && verify t l p.dst (offset+1) (E w) (k-2+p.move.gain) ps

variable {x y : Row} {b : Int} {m n i j k l w r offset : Nat} {s t u : Class}

theorem Packed.next (h : Packed x b w) : Packed (frame x 1) b (E w) := by
  intro i
  rw [tick,E_bit,show b+↑i+1=b+↑(i+1:Nat) by omega,show b+↑i+2=b+↑(i+2:Nat) by omega,h,h,h]

theorem Packed.after (h : Packed x b w) (n : Nat) : Packed (frame x n) b (evolve w n) := by
  induction n generalizing x w with
  | zero => rw [origin,evolve];exact h
  | succ n ih => rw [evolve,Nat.add_comm,add];exact ih h.next

theorem Packed.input (h : Packed x b w) (le : 2≤k) :
    Fits x (b+k-2) 2 ((w >>> (k-2)) &&& 3) := by
  intro i hi
  rw [Nat.testBit_and,Nat.testBit_shiftRight,show 3=Rule30.Plan.Packed.ones 2 by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,
    show b+↑k-2+↑i=b+↑(k-2+i:Nat) by omega,h]

theorem checked (ps : List Point) (h : verify t l s offset w k ps=true) :
    Route s t offset w k ps.length l := by
  induction ps generalizing s w k offset with
  | nil =>
    simp only [verify,decide_eq_true_eq] at h
    intro b x y _ e
    rw [List.length_nil,origin,origin,← h.1,← h.2]
    exact ⟨e,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons p ps ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨bound,a,d,q⟩,e⟩ := h
    intro b x y r z
    have go : Bond p.dst (frame x 1) (frame y 1) (b+↑(k-2+p.move.gain:Nat)) := by
      rw [show b+↑(k-2+p.move.gain:Nat)=b+k-2+p.move.gain by omega]
      exact q.advance z (by rw [d];exact r.input a)
    obtain ⟨last,rest⟩ := ih e _ _ _ r.next go
    rw [List.length_cons]
    constructor
    · rw [Nat.add_comm,add,add];exact last
    intro i hi j hj
    cases i with
    | zero =>
      rw [Nat.add_zero] at hj
      rw [origin,origin];exact z.1 j (by omega)
    | succ i =>
      rw [show offset+(i+1)=offset+1+i by omega] at hj
      rw [Nat.add_comm i,add,add];exact rest _ (by omega) _ hj

theorem evolve_add (w n m : Nat) : evolve w (n+m)=evolve (evolve w n) m := by
  induction n generalizing w with
  | zero => rw [Nat.zero_add,evolve]
  | succ n ih => rw [Nat.succ_add,evolve,evolve,ih]

theorem Route.combine (a : Route s t offset (evolve w i) k n l)
    (z : Route t u (offset+n) (evolve w (i+n)) l m r) :
    Route s u offset (evolve w i) k (n+m) r := by
  intro b x y h e
  rw [add,add]
  rw [evolve_add] at z
  obtain ⟨v,f⟩ := a _ _ _ h e
  obtain ⟨q,g⟩ := z _ _ _ (h.after _) v
  refine ⟨q,?_⟩
  intro d hd j hj
  by_cases small : d<n
  · exact f _ small _ hj
  have p := g (d-n) (by omega) j (by rw [show offset+n+(d-n)=offset+d by omega];exact hj)
  rw [← add,← add,show n+(d-n)=d by omega] at p
  exact p

end Rule30.Rotor.Front
