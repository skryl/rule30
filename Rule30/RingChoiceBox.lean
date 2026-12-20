import Rule30.Cascade

/-!
Elementary finite alphabets for the extraction of independent symbols
from a noisy trace. Only the availability of a finite table is needed.
-/
namespace Rule30.RingChoice.Box
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Bound (α : Type) where
  size : Nat
  index : α → Nat
  limit : ∀a,index a<size
  unique : ∀a b,index a=index b → a=b

namespace Bound
variable {α β γ : Type}

def two : Bound Bool :=
  ⟨2,Bool.toNat,fun b => by cases b <;> decide,fun a b => by cases a <;> cases b <;> decide⟩

def one : Bound Unit := ⟨1,fun _ => 0,by simp,by simp⟩

def pair (p : Bound α) (q : Bound β) : Bound (α × β) where
  size := p.size*q.size
  index x := p.index x.1*q.size+q.index x.2
  limit x := by
    have a := Nat.mul_le_mul_right q.size (p.limit x.1)
    have b := q.limit x.2
    rw [Nat.succ_mul] at a
    omega
  unique x y h := by
    have a := q.limit x.2
    have b := q.limit y.2
    have s : p.index x.1=p.index y.1 := by
      rcases Nat.lt_trichotomy (p.index x.1) (p.index y.1) with e|e|e
      · have z := Nat.mul_le_mul_right q.size e
        rw [Nat.succ_mul] at z
        omega
      · exact e
      have z := Nat.mul_le_mul_right q.size e
      rw [Nat.succ_mul] at z
      omega
    rw [s] at h
    exact Prod.ext (p.unique _ _ s) (q.unique _ _ (by omega))

def via (q : Bound β) (f : α → β) (h : ∀a b,f a=f b → a=b) : Bound α :=
  ⟨q.size,fun a => q.index (f a),fun _ => q.limit _,fun a b e => h a b (q.unique _ _ e)⟩

def vector (q : Bound β) : (n : Nat) → Bound (Fin n → β)
  | 0 => one.via (fun _ => ()) (by intro a b _; funext i;exact Fin.elim0 i)
  | n+1 => (q.pair (q.vector n)).via (fun f => (f 0,fun i => f i.succ)) (by
    intro a b e
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.fst e
    | succ i => exact congrFun (congrArg Prod.snd e) i)

open Classical in
noncomputable def table (p : Bound α) (q : Bound β) [Inhabited β] : Bound (α → β) :=
  (q.vector p.size).via (fun f i =>
    if h : ∃a,p.index a=i.val then f h.choose else default) (by
      intro f g h
      funext a
      have e : ∃b,p.index b=(⟨p.index a,p.limit a⟩ : Fin p.size).val := ⟨a,rfl⟩
      have u := congrFun h ⟨p.index a,p.limit a⟩
      dsimp only at u
      rw [dif_pos e,dif_pos e,p.unique _ a e.choose_spec] at u
      exact u)

theorem collide (p : Bound α) (f : Nat → α) :
    ∃ i j,i<j ∧ j≤p.size ∧ f i=f j := by
  obtain ⟨i,j,a,b,h⟩ := Cascade.duplicate p.size (fun i => p.index (f i)) (fun i => p.limit _)
  exact ⟨i,j,a,b,p.unique _ _ h⟩

end Bound
end Rule30.RingChoice.Box
