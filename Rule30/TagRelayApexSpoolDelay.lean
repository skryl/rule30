import Rule30.TagRelayApexSpoolFeedback

/-! A recurring data path. The 01 decision controls the next 0110
append five visits later, even across a second, independent 01 decision.
Two complete rounds later it also returns to the original input. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

def pair (a b : Bool) : Word := a::(if b then Tag.bits "10" else Tag.bits "0110")
def Only (e : Edits) := ∀n,n%4≠0 → e n=none
def plainStep (j : Cursor) (w : Word) := pop j (front w) w

theorem four (a b u : Bool) :
    plainStep 3 (plainStep 2 (plainStep 1 (pop 0 u (pair a b))))=pair b (!u) :=
  by decide +revert +kernel

theorem second (a b u : Bool) : front (pop 0 u (pair a b))=b ∧ pop 0 u (pair a b)≠[] :=
  by decide +revert +kernel

theorem aligned (m d : Nat) : cursor (4*m+d)=cursor d := by
  apply Fin.ext
  change (4*m+d)%4=d%4
  rw [Nat.mul_add_mod]

variable {x : Row} {e : Edits} {i : Nibble} {m : Nat} {a b : Bool}

theorem only_legal (p : Only e) : Legal e := by
  intro n
  by_cases a : n%4=0
  · exact Or.inl a
  exact Or.inr (Or.inr (by rw [p n a];simp))

theorem settled (g : Prepared x i) (p : Only e) (j : Nat) (z : j%4≠0) :
    word i e (j+1)=plainStep (cursor j) (word i e j) := by
  rw [decision g (only_legal p),selected_value,p _ z,physical g (only_legal p)]
  rfl

theorem pair_step (g : Prepared x i) (p : Only e) (h : word i e (4*m)=pair a b) :
    word i e (4*m+4)=pair b (!(delivered x e (4*m))) ∧
    sent x e (4*m+1)=b ∧ word i e (4*m+1)≠[] := by
  have z : cursor (4*m)=0 := aligned m 0
  rw [settled g p (4*m+3) (by omega),settled g p (4*m+2) (by omega),
    settled g p (4*m+1) (by omega),physical g (only_legal p),decision g (only_legal p) (4*m),
    aligned m 3,aligned m 2,aligned m 1,h,z]
  exact ⟨four _ _ _,second _ _ _⟩

theorem pair_alive (g : Prepared x 15) (p : Only e) (m : Nat) :
    ∃a b,word 15 e (4*m)=pair a b := by
  induction m with
  | zero => exact ⟨false,true,rfl⟩
  | succ m ih =>
    obtain ⟨a,b,h⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨_,_,(pair_step g p h).1⟩

/-- The returned value is read from the trajectory, including across
arbitrary later replacements at the 01 cursor. -/
theorem delay (g : Prepared x 15) (p : Only e) (m : Nat) :
    let u := Lamp.trace x e (Retry.tick (4*m)) 42512
    Lamp.trace x e (Retry.tick (4*m+5)) 42512=(!u) ∧
    sent x e (4*m+8)=(!u) ∧
    inspect x e (4*m+6)=(inspect x e (4*m+5)).tail ++
      if u then [] else Tag.bits "0110" := by
  obtain ⟨a,b,h⟩ := pair_alive g p m
  have q := pair_step g p (m:=m+1) (a:=b) (b:= !(delivered x e (4*m)))
    (by rw [Nat.mul_succ];exact (pair_step g p h).1)
  rw [Nat.mul_succ,show 4*m+4+1=4*m+5 by omega] at q
  have d : Lamp.trace x e (Retry.tick (4*m+5)) 42512= !(delivered x e (4*m)) := by
    rw [Lamp.sample,selected_value,p (4*m+5) (by omega),q.2.1]
    rfl
  dsimp only
  rw [Lamp.sample x e (4*m),inspect_eq g,inspect_eq g,
    consume g (only_legal p) (n:=4*m+5) q.2.2,d,aligned m 5]
  refine ⟨rfl,?_,?_⟩
  · rw [physical g (only_legal p)]
    change front (word 15 e (4*m+4+4))=_
    rw [q.1]
    rfl
  cases delivered x e (4*m) <;> rfl

end Rule30.TagRelay.Apex.Pin.Spool
