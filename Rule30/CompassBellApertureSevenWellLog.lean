import Rule30.CompassBellApertureSevenWellPair

namespace Rule30.Watched.Control.Seven.Edge.Well
open Spring (expect block Controls)
open FeedRail

variable {σ : Scheme}

structure Visit {P : Profile} (σ : Engine P) (b e : Bool) (a c : Config σ) where
  lead : Nat
  head : Config σ
  rest : Nat
  before : (scanner σ).Clear a lead head
  trigger : Fires σ b head
  after : (scanner σ).Clear (choose σ b e head) rest c

theorem linkedAll (σ : Scheme) (b : Bool) (v : Controls) :
    let s := Spring.initial σ.gate b
    ∃ c : Nat → Config σ,
      c 0=initial σ b ∧ (∀ n,Linked σ (560*n) (expect σ.gate b v n)
        (shift (150*n) (block s v n)) (c n)) ∧
      Nonempty (∀ n,Visit σ (expect σ.gate b v n) (v n) (c n) (c (n+1))) := by
  let s := Spring.initial σ.gate b
  let state (n : Nat) := {a // Linked σ (560*n) (expect σ.gate b v n)
    (shift (150*n) (block s v n)) a}
  let start : state 0 := ⟨initial σ b,by rw [Nat.mul_zero,shift_zero];exact linked σ b⟩
  have next (n : Nat) (x : state n) : ∃ y : state (n+1),
      Nonempty (Visit σ (expect σ.gate b v n) (v n) x.val y.val) := by
    obtain ⟨c,⟨i,y,j,u,w,t⟩,l⟩ := x.property.cycle (v n)
    rw [Spring.advance_eq,moved,←Spring.translate,moved (150*n),←shifts,
      show (↑(150*n:Nat):Int)=150*n by omega] at l
    have f : Linked σ (560*(n+1)) (expect σ.gate b v (n+1)) (shift (150*(n+1)) (block s v (n+1))) c := by
      rw [Nat.mul_succ,Nat.mul_succ,block,expect];exact l
    exact ⟨⟨c,f⟩,⟨⟨i,y,j,u,w,t⟩⟩⟩
  let path := Nat.rec (motive:=state) start (fun n x => Classical.choose (next n x))
  exact ⟨fun n => (path n).val,congrArg (fun x : state 0 => x.val) (show path 0=start by rfl),fun n => (path n).property,
    ⟨fun n => Classical.choice (Classical.choose_spec (next n (path n)))⟩⟩

def times (u w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => times u w n+u n+1+w n

def stamp (u w : Nat → Nat) (n : Nat) := times u w n+u n

theorem interval (u w : Nat → Nat) (n : Nat) :
    times u w n≤stamp u w n ∧ stamp u w n<times u w (n+1) := by
  rw [stamp,times];omega

theorem later (u w : Nat → Nat) {n m : Nat} (h : n<m) : stamp u w n<times u w m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases v : n=m
    · subst m;exact (interval u w n).2
    have := ih (by omega)
    rw [times];omega

theorem includes (u w : Nat → Nat) (i : Nat) :
    ∃ n,times u w n≤i ∧ i<times u w (n+1) := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,by rw [times];omega⟩
  | succ i ih =>
    obtain ⟨n,l,r⟩ := ih
    by_cases h : i+1<times u w (n+1)
    · exact ⟨n,by omega,h⟩
    exact ⟨n+1,by omega,by rw [times];omega⟩

end Rule30.Watched.Control.Seven.Edge.Well
