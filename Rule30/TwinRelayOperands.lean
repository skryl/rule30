import Rule30.TwinRelayLiteral

/-!
Changing the k-th operand of the NAND stream changes the initial
row only on an interval of length 6k+1. At the k-th command exactly
one raw cell differs throughout the sampled window.
-/
namespace Rule30.Twin.Loop
open RingScan

variable {x y : Tape} {k i : Nat}

theorem packet_cells (a b : Bool) (h : i≠0) :
    code ⟨a,true,false⟩ i=code ⟨b,true,false⟩ i := by
  unfold code
  split <;> first | contradiction | rfl

theorem attached (t : Tape) (a b : Bool) (h : i≠0) :
    attach (.pair ⟨a,true,false⟩) t i=attach (.pair ⟨b,true,false⟩) t i := by
  simp only [attach,Instruction.bits,packet_cells a b h]

theorem restrict (x y : Tape) (k : Nat) (h : ∀ j,j≠k → x j=y j) (i : Nat)
    (off : i<71*k ∨ 77*k<i) :
    stream (nandScript x) i=stream (nandScript y) i := by
  induction k generalizing x y i with
  | zero =>
    have t : tail (nandScript x)=tail (nandScript y) := by
      funext j
      rw [tail,tail,nandScript,nandScript,h _ (by omega)]
    rw [expansion (nandScript x),expansion (nandScript y),t]
    exact attached _ _ _ (by omega)
  | succ k ih =>
    let a := fun j => x (j+1)
    let b := fun j => y (j+1)
    have e (j : Nat) (w : j≠k) : a j=b j := h _ (by omega)
    by_cases u : i<71
    · have d : nandScript x 0=nandScript y 0 := by
        rw [nandScript,nandScript,h _ (by omega)]
      rw [expansion (nandScript x),expansion (nandScript y),d]
      exact prefix_attach _ (n:=0) (fun _ t => by omega) u
    rw [show i=i-71+71 by omega,rest,rest]
    exact prep_local (fun j _ _ => ih a b e j (by omega))

theorem cell_extent (x : Tape) (k : Nat) (a v : Bool) (i : Nat)
    (h : i<address k+4 ∨ address k+4+6*k<i) :
    input (nandScript (replace x k a)) v i=input (nandScript x) v i := by
  unfold address at h
  by_cases l : i<9
  · simp only [input,if_pos l]
  simp only [input,if_neg l,if_neg (show ¬i<5 by omega)]
  exact restrict _ _ k (fun _ u => if_neg u) _ (by omega)

theorem one_operand (x : Tape) (k : Nat) (a v : Bool) (i : Nat) (h : i<span (3*k)) :
    view (nandScript (replace x k a)) v k i=
      replace (view (nandScript x) v k) (address k+4) a i := by
  conv => rhs; rw [replace]
  by_cases u : i<address k+4
  · rw [if_neg (by omega),view,view,run_eq,run_eq]
    exact local_steps _ _ (fun _ _ _ => cell_extent _ _ _ _ _ (.inl (by omega)))
  obtain ⟨j,t⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  rw [seen _ _ _ _ h,seen _ _ _ _ h,t]
  rw [(running _ _ _).read,(running _ _ _).read]
  have w : shift (nandScript (replace x k a)) (k+1)=shift (nandScript x) (k+1) := by
    funext l
    rw [shift,shift,nandScript,nandScript,replace,if_neg (by omega)]
  rw [w]
  by_cases b : j=0
  · subst j
    rw [if_pos (by omega),nandScript,replace,if_pos rfl]
    rfl
  rw [if_neg (by omega)]
  exact attached _ _ _ b

theorem always_true (v : Bool) (k : Nat) :
    view (nandScript white) v (k+1) (address (k+1))=
      (!view (nandScript white) v k (address k)) := by
  obtain ⟨a,b,c⟩ := nand_actual white v k
  rw [c,b,a,white,nand]
  simp

end Rule30.Twin.Loop
