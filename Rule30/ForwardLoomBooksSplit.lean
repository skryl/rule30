import Rule30.ForwardLoomBooksRank

/-! The incoming scale doubles at every frame. All earlier
contributions remain strictly smaller than its next value.
A single equality test at the end therefore checks every record. -/
namespace Rule30.SparseTag.Books
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank put)

def account (m a : Nat) (z : Int) : Line → Int
  | [] => z
  | some b::xs => account (2*m) a (shift a z b) xs
  | none::xs => account (2*m) m (z-m) xs

def suffix : Records → Line
  | [] => []
  | y::ys => none::(letters y++suffix ys)

def body (x : Bits) (ys : Records) := letters x++suffix ys

theorem closedBody (x : Bits) (ys : Records) : body x ys++[none]=book (x::ys) := by
  induction ys generalizing x with
  | nil => simp [body,suffix,book,closed]
  | cons y ys ih =>
    rw [body,suffix,List.append_assoc,List.cons_append,←body,ih]
    simp [book,closed]

theorem all (xs : Line) : ∃ x ys,body x ys=xs := by
  induction xs with
  | nil => exact ⟨[],[],rfl⟩
  | cons a xs ih =>
    obtain ⟨x,ys,rfl⟩ := ih
    cases a with
    | none => exact ⟨[],x::ys,rfl⟩
    | some b => exact ⟨b::x,ys,rfl⟩

theorem packed {m a : Nat} {z : Int} (l : a≤m) (h : Small m z) (x : Bits) (ys : Line) :
    ∃ k,Small k (push a z x) ∧
      account m a z (letters x++ys)=account k a (push a z x) ys := by
  induction x generalizing m z with
  | nil => exact ⟨m,h,rfl⟩
  | cons b x ih =>
    have g : Small (2*m) (shift a z b) := by
      unfold Small at *
      cases b <;> simp [shift] <;> omega
    exact ih (by omega : a≤2*m) g

theorem independent {m a : Nat} {z : Int} (l : a≤m) (h : Small m z)
    (x : Bits) (ys : Records) :
    account m a z (body x ys)=0 ↔ push a z x=0 ∧ zero ys := by
  induction ys generalizing x m a z with
  | nil =>
    obtain ⟨k,_,e⟩ := packed l h x []
    rw [body,suffix,e,account]
    simp [zero]
  | cons y ys ih =>
    obtain ⟨k,g,e⟩ := packed l h x (suffix (y::ys))
    rw [body,e,suffix,account,←body]
    have b : Small (2*k) (push a z x-k) := by unfold Small at *;omega
    rw [ih (by omega : k≤2*k) b,distinct g]
    simp only [zero,List.forall_mem_cons,and_assoc]

def charge (xs : Line) := account 2 1 0 xs

theorem exact (x : Bits) (ys : Records) :
    charge (body x ys)=0 ↔ zero ((false::x)::ys) := by
  have h := independent (by decide : 1≤2) (show Small 2 0 by unfold Small;omega) x ys
  have g : push 1 0 x=rank (false::x) := by
    have e := stretch 1 0 x
    rw [Int.mul_zero,Int.natCast_one,Int.one_mul] at e
    exact e
  rw [charge,h,g]
  simp [zero]

end Rule30.SparseTag.Books
