import Rule30.DoubleTapeSocketRun

/-! A change on an even clock forces a physical controlled-NOT
on its immediate neighbor. The two rays above the control have to
be zero together at least once in each block. Repeating the same
offset alternates the control. This only uses a single rightmost
difference, so it works at every depth of a raw binary register. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler
set_option Elab.async false

def Cnot (x : Row) (j : Int) :=
  x (j+1)=false ∧ x (j+2)=false ∧
    frame x 1 (j-1)=(x (j-1) ^^ x j) ∧ frame x 1 j=x j

variable {x y : Row} {j : Int} {p : Nat}

theorem Cnot.of_clear (a : x (j+1)=false) (b : x (j+2)=false) : Cnot x j := by
  refine ⟨a,b,?_,?_⟩
  · rw [tick,Int.sub_add_cancel,show j-1+2=j+1 by omega,a,Bool.or_false]
  rw [tick,a,b,Bool.or_false,Bool.xor_false]

private theorem invert (x y : Bool) (h : x≠y) : x=(!y) := by
  cases x <;> cases y <;> simp_all

private theorem opportunity (even : p%2=0) (h : Rightmost (frame x p) x j) :
    ∃ t<p, Cnot (frame x t) j := by
  apply Classical.byContradiction
  intro never
  have toggle (t : Nat) (ht : t<p) : frame x (t+1) j=(!frame x t j) := by
    have any : (frame x t (j+1) || frame x t (j+2))=true := by
      cases a : frame x t (j+1) <;> cases b : frame x t (j+2) <;> try rfl
      exact False.elim (never ⟨t,ht,Cnot.of_clear a b⟩)
    rw [Ruler.add,tick,any,Bool.xor_true]
  have pair (n : Nat) (hn : 2*n≤p) : frame x (2*n) j=x j := by
    induction n with
    | zero => rw [Nat.mul_zero,Ruler.origin]
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,toggle _ (by omega),toggle _ (by omega),
        Bool.not_not,ih (by omega)]
  exact h.1 (by simpa [show 2*(p/2)=p by omega] using pair (p/2) (by omega))

def Pulse (x : Row) (j : Int) (p t : Nat) :=
  Cnot (frame x t) j ∧ frame x (t+p) j=(!frame x t j)

/-- A single offset for the entire orbit, with an actual
hold/write alternation on the target ray. -/
theorem recurring (even : p%2=0) (h : Rightmost (frame x p) x j) :
    ∃ δ<p, ∀ m, Pulse x j p (p*m+δ) := by
  obtain ⟨δ,lt,f⟩ := opportunity even h
  have move (t : Nat) : Rightmost (frame x (t+p)) (frame x t) j := by
    rw [Nat.add_comm,add]
    exact Ruler.front h t
  have gate (m : Nat) : Cnot (frame x (p*m+δ)) j := by
    induction m with
    | zero => simpa using f
    | succ m ih =>
      rw [Nat.mul_succ,show p*m+p+δ=p*m+δ+p by omega]
      have a := move (p*m+δ)
      exact Cnot.of_clear ((a.2 _ (by omega)).trans ih.1) ((a.2 _ (by omega)).trans ih.2.1)
  exact ⟨δ,lt,fun m => ⟨gate m,invert _ _ (move _).1⟩⟩

/-- Change either or both inputs at the sampling time using
only their original two sites. All other cells are identical
initially, and the higher rays agree for all time. -/
def Variant (y x : Row) (j : Int) := ∀ i, i<j-1 ∨ j<i → y i=x i

theorem Variant.high (h : Variant y x j) (t : Nat) (i : Int) (hi : j<i) :
    frame y t i=frame x t i :=
  Ruler.same (a:=j+1) (fun _ h' => h _ (.inr (by omega))) t _ (by omega)

theorem Variant.held (h : Variant y x j) (t : Nat) :
    frame y t j=frame x t j ↔ y j=x j := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro ne
    exact (Ruler.front (j:=j) (x:=y) (y:=x) ⟨ne,fun i hi => h i (.inr hi)⟩ t).1 e
  intro eq
  apply Ruler.same (a:=j) _ t _ (by omega)
  intro i hi
  by_cases lt : i=j
  · subst i
    exact eq
  exact h i (.inr (by omega))

theorem Pulse.variant {t : Nat} (h : Pulse x j p t) (e : Variant y x j) :
    Pulse y j p t := by
  have a := (e.high t (j+1) (by omega)).trans h.1.1
  have b := (e.high t (j+2) (by omega)).trans h.1.2.1
  refine ⟨Cnot.of_clear a b,?_⟩
  by_cases eq : y j=x j
  · rw [(e.held _).mpr eq,(e.held _).mpr eq,h.2]
  rw [invert _ _ (mt (e.held _).mp eq),invert _ _ (mt (e.held t).mp eq),h.2]

private theorem one (x : Row) (j : Int) (t : Nat) (a : Bool) :
    ∃ z, (∀ i≠j, z i=x i) ∧ frame z t j=a := by
  by_cases eq : frame x t j=a
  · exact ⟨x,fun _ _ => rfl,eq⟩
  have h : Rightmost (Rhythm.flip x j) x j :=
    ⟨by rw [Rhythm.flip,if_pos rfl];simp,fun _ hi => if_neg (by omega)⟩
  exact ⟨_,fun _ hi => if_neg hi,(invert _ _ (Ruler.front h t).1).trans
    (invert _ _ (Ne.symm eq)).symm⟩

theorem program (x : Row) (j : Int) (t : Nat) (a b : Bool) :
    ∃ y, Variant y x j ∧ frame y t (j-1)=a ∧ frame y t j=b := by
  obtain ⟨z,h,g⟩ := one x j t b
  obtain ⟨y,q,e⟩ := one z (j-1) t a
  exact ⟨y,fun i hi => (q i (by omega)).trans (h i (by omega)),e,
    (Ruler.same (a:=j) (fun _ hi => q _ (by omega)) t j (by omega)).trans g⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
