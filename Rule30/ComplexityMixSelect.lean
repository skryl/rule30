import Std

/-!
Choose parity tests for a whole list of nonzero vectors.
The argument counts failures on a list, allowing repeated items.
No probability distribution or assumption of independence is needed.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}


def miss (l : List α) (p : α → Bool) := l.filter fun a => !(p a)

theorem failed {a : α} {l : List α} {p : α → Bool} :
    a ∈ miss l p ↔ a ∈ l ∧ p a=false := by simp [miss]

theorem fewer (l : List α) (p q : α → Bool)
    (h : ∀a∈l,p a=true → q a=true) : (miss l q).length≤(miss l p).length := by
  have e : miss l q=miss (miss l p) q := by
    rw [miss,miss,miss,List.filter_filter]
    apply List.filter_congr
    intro a j
    cases d : p a
    · simp
    simp [h a j d]
  rw [e]
  exact List.length_filter_le _ _

theorem count (l : List α) (p f : α → Bool) :
    (miss l f).length + (miss l (fun a=>p a ^^ f a)).length + (miss l p).length =
      l.length + 2*(miss (miss l p) f).length := by
  unfold miss
  induction l with
  | nil => rfl
  | cons x l ih =>
    dsimp only at ih
    cases e : p x <;> cases d : f x <;>
      simp only [List.filter_cons,e,d,Bool.not_false,Bool.not_true,Bool.false_xor,
        Bool.true_xor,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

def parity (f : β → Bool) : List β → Bool
  | [] => false
  | i::is => f i ^^ parity f is

theorem same (is : List β) (f g : β → Bool)
    (h : ∀i∈is,f i=g i) : parity f is=parity g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [parity,parity,h i (by simp),ih (fun j l=>h j (List.mem_cons_of_mem _ l))]

def dot (is : List β) (u m : β → Bool) := parity (fun i=>u i && m i) is

theorem half [DecidableEq β] (is : List β) (nd : is.Nodup)
    (u : α → β → Bool) (l : List α) (nonzero : ∀a∈l,∃i∈is,u a i=true) :
    ∃m : β → Bool,2*(miss l (fun a=>dot is (u a) m)).length ≤ l.length := by
  induction is generalizing l with
  | nil =>
    have e : l=[] := by
      cases l with
      | nil => rfl
      | cons a l => obtain ⟨_,e,_⟩ := nonzero a (by simp);contradiction
    exact ⟨fun _=>false,by rw [e];exact Nat.le_refl _⟩
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let p := fun a=>u a i
    obtain ⟨m,h⟩ := ih tail (miss l p) (by
      intro a e
      obtain ⟨j,w,g⟩ := nonzero a (failed.mp e).1
      rcases List.mem_cons.mp w with rfl|t
      · exact Bool.noConfusion (g.symm.trans (failed.mp e).2)
      exact ⟨j,t,g⟩)
    let f := fun a=>dot is (u a) m
    let ext := fun (b : Bool) j => if j=i then b else m j
    have q (b : Bool) (a : α) : dot (i::is) (u a) (ext b)=((p a && b) ^^ f a) := by
      unfold dot
      rw [parity,show ext b i=b by simp [ext]]
      exact congrArg (fun x => (p a && b) ^^ x) (same is _ _ (by
        intro j e
        simp only [ext,if_neg (show j≠i from fun h=>fresh (h ▸ e))]))
    have c := count l p f
    change 2*(miss (miss l p) f).length ≤ _ at h
    by_cases r : 2*(miss l f).length ≤ l.length
    · refine ⟨ext false,?_⟩
      simpa only [q,Bool.and_false,Bool.false_xor] using
        (show 2*(miss l (fun a=>f a)).length ≤ l.length from r)
    refine ⟨ext true,?_⟩
    simp only [q,Bool.and_true]
    omega

end Rule30.Complexity.Uniform.Mix
