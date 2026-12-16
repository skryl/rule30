import Rule30.PentaTollSwiftBootSparse

/-! Sparse tests may be restricted to their finite cones. A
finite support is represented as a list of offsets to toggle in a
fixed periodic eastern background. Its physical width can depend on
the offsets, independently of their number. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def Scope (P : Test) (r : Nat → Nat) :=
  ∀n,∀u v : List Nat,(∀i,i<r n → (i∈u ↔ i∈v)) → (P u n ↔ P v n)
def Finite (P : Test) (r : Nat → Nat) (b n : Nat) :=
  ∃s : List Nat,s.length≤b ∧ (∀i,i∈s → i<r n) ∧ P s n

variable {P : Test} {r : Nat → Nat}

theorem Scope.locality (q : Scope P r) : Local P := fun n=>⟨_,q n⟩

theorem Scope.trim (q : Scope P r) (s : List Nat) (n : Nat) (h : P s n) :
    P (s.filter (fun i=>decide (i<r n))) n := by
  apply (q n s _ ?_).mp h
  intro i l
  simp [List.mem_filter,l]

theorem Scope.one (q : Scope P r) (d : Down P) (b : Nat) :
    (∀n,Finite P r b n) ↔ ∃s : List Nat,s.length≤b ∧ ∀n,P s n := by
  rw [←fixed d q.locality b]
  constructor
  · intro h n
    obtain ⟨s,l,_,e⟩ := h n
    exact ⟨s,l,e⟩
  intro h n
  obtain ⟨s,l,e⟩ := h n
  refine ⟨_,Nat.le_trans (List.length_filter_le _ _) l,?_,q.trim s n e⟩
  intro i u
  simpa using (List.mem_filter.mp u).2

theorem upper {x y : Row} {a : Int} (e : ∀i : Int,i<a → x i=y i) (t : Nat) :
    ∀i : Int,i+↑t<a → run x t i=run y t i := by
  induction t with
  | zero => simpa [run] using e
  | succ t ih =>
    intro i l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def width : List Nat → Nat
  | [] => 0
  | j::s => max (j+1) (width s)

theorem bound {s : List Nat} {i : Nat} (h : i∈s) : i<width s := by
  induction s with
  | nil => simp at h
  | cons j s ih =>
    rw [width]
    rcases List.mem_cons.mp h with rfl|u
    · omega
    have := ih u
    omega

def patch (e : Period) (s : List Nat) :=
  List.ofFn (fun i : Fin (width s*e.bits.length)=>e.read i.val ^^ decide (i.val∈s))

theorem bit (e : Period) (s : List Nat) (i : Nat) :
    (if a : i<(patch e s).length then (patch e s)[i] else e.read (i-(patch e s).length))=
      (e.read i ^^ decide (i∈s)) := by
  split
  · simp only [patch,List.getElem_ofFn]
  rename_i k
  rw [patch,List.length_ofFn] at k
  have h : width s≤width s*e.bits.length := Nat.le_mul_of_pos_right _ e.positive
  have t : i∉s := fun u=>k (Nat.lt_of_lt_of_le (bound u) h)
  rw [decide_eq_false t,Bool.xor_false,patch,List.length_ofFn,Period.read,Period.read]
  apply congrArg e.bits.get
  apply Fin.ext
  have z := Nat.add_mul_mod_self_right (i-width s*e.bits.length) (width s) e.bits.length
  simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt k)] using z.symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
