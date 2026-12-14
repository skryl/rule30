import Rule30.RingAddition
import Rule30.RingCompile

/-!
One preliminary write makes the adder operands themselves earlier
results on those rays. At all later samples an overflow change leaves
a difference in every interval of the stated length.
-/
namespace Rule30.RingScan.Add

def load (p : Program) (n : Nat) (c : Bool) := push (seed p n c)
def loaded (p : Program) (n : Nat) (c : Bool) : Setup :=
  ⟨load p n c,1+offset p n c,source p n c,by
    rw [passes_add,load]
    change passes (scan (push _)) _=_
    rw [recover];rfl⟩

def moment (n r : Nat) := time (endPos n) r
def record (p : Program) (n : Nat) (c : Bool) (r : Nat) :=
  atTime (load p n c) (moment n r)

variable {p q : Program} {n k : Nat} {c : Bool}

theorem finite (p : Program) (n : Nat) (c : Bool) (i : Nat) (hi : endPos n+2≤i) :
    load p n c i=false := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [load,show endPos n+2+r=endPos n+r+2 by omega,push,quiet _ _ _ _ (by omega),
    quiet _ _ _ _ (by omega),quiet _ _ _ _ (by omega)]
  rfl

theorem retimed (p : Program) (n : Nat) (c : Bool) (r i : Nat)
    (hi : i<capacity (endPos n) (1+r)) :
    record p n c (1+r) i=passes (seed p n c) r i := by
  rw [record,moment,readout _ _ _ _ hi,passes_add,load]
  change passes (scan (push _)) _ _=_
  rw [recover]

theorem room (n r i : Nat) (hi : i<endPos n) : i<capacity (endPos n) (1+r) := by
  have := enough (endPos n) (1+r)
  omega

theorem reused (h : k<n) :
    load p n c (mark k)=((p k).v ^^ !(p k).a) ∧
    record p n c 1 (mark k)=(p k).v ∧
    record p n c 2 (mark k)=(p k).sum (carry p c k) := by
  have a : mark k<endPos n := by unfold mark endPos index;omega
  have z : load p n c (mark k)=((p k).v ^^ !(p k).a) := by
    rw [load,mark,push,stored h _ (by decide),stored h _ (by decide)]
    have e : seed p n c (index k)=(!(p k).a) := (literal h).1
    rw [e]
    simp [code]
  rw [retimed _ _ _ 0 _ (room _ _ _ a),retimed _ _ _ 1 _ (room _ _ _ a)]
  exact ⟨z,(literal h).2.1,(result h).1⟩

theorem loaded_sum (a b : Tape) (n : Nat) (c : Bool) :
    value a n+value b n+c.toNat=
      value (marks (record (binary a b) n c 2)) n+
      2^n*(marks (record (binary a b) n c 2) n).toNat := by
  have z : marks (record (binary a b) n c 2) n=carry (binary a b) c n := by
    rw [marks,retimed _ _ _ 1 _ (room _ _ _ (by unfold mark endPos;omega))]
    exact final_bit _ _ _
  rw [z]
  apply total
  intro i h
  rw [marks]
  exact (reused (p:=binary a b) (c:=c) (n:=n) (k:=i) h).2.2

theorem recover_tail (p : Program) (n : Nat) (c : Bool) (r i : Nat)
    (lo : endPos n≤i) (hi : i<capacity (endPos n) (2+r)) :
    steps (record p n c (2+r)) r i=carry p c n := by
  have e : 2+r=1+(1+r) := by omega
  rw [e] at hi ⊢
  have u : steps (record p n c (1+(1+r))) r i=steps (passes (seed p n c) (1+r)) r i :=
    local_steps _ _ (fun _ _ _ => retimed _ _ _ _ _ (by omega))
  rw [u,passes_add,cancel]
  exact tail _ _ _ _ lo

theorem dense {a b : Bool} (diff : carry p a n≠carry q b n) (r j : Nat)
    (lo : endPos n≤j) (hi : j+2*r<capacity (endPos n) (2+r)) :
    ∃ i,j≤i ∧ i≤j+2*r ∧ record p n a (2+r) i≠record q n b (2+r) i := by
  apply Classical.byContradiction
  intro bad
  have eq : steps (record p n a (2+r)) r (j+2*r)=steps (record q n b (2+r)) r (j+2*r) :=
    local_steps _ _ (fun i h e => Classical.byContradiction (fun v => bad ⟨i,by omega,h,v⟩))
  rw [recover_tail _ _ _ _ _ (by omega) hi,recover_tail _ _ _ _ _ (by omega) hi] at eq
  exact diff eq

end Rule30.RingScan.Add
