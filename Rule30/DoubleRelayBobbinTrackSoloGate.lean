import Rule30.DoubleRelayBobbinTrackSoloStep

/-! An octal carry check on each generated symbol. The measured stride must complete the current low digit to seven. A single contrary reading disables every later report. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Retry.Sparse

def check (z : Nat) (b : Bool) : Bool :=
  decide ((z / 2^(3*Single.address z))%8 + (if b then 1 else 3) = 7)

/-- Reserve 2 as a permanently dark state. Every genuine reading
either starts at 0 or has an odd low digit. Reject address skips
even in malformed prefixes, so the next query needs no external rank. -/
def gate (p : CTS.Program) (g : Nat) (f : End.Code) (z : Nat) (x : Bool) : Nat :=
  let d := turn p g f z x
  if z=2 ∨ Single.address d.2≠Single.address z+1 ∨ (complete f z=true ∧ check z d.1=false)
  then 2 else d.2

variable {p : CTS.Program} {n z : Nat} {f : End.Code} {w : Word} {b : Bool}

theorem dark (p : CTS.Program) (g : Nat) (f : End.Code) (x : Bool) :
    gate p g f 2 x=2 := by simp [gate]

theorem Valid.good (h : Valid p w n z) : z≠2 := by
  intro e
  have k := h.count
  rw [e,Single.address,if_neg (by decide)] at k
  subst n
  have u : ∃v, z/2^(3*0)=Queue.body v := by
    cases h with
    | first s _ => exact ⟨_,(Retry.Sparse.Single.parts (Retry.Sparse.Single.layout_early s)).1⟩
    | later s => exact ⟨_,(Retry.Sparse.Single.parts (Retry.Sparse.Single.layout_late p w 0 s)).1⟩
  obtain ⟨v,r⟩ := u
  rw [e,show 2/2^(3*0)=2 by decide] at r
  cases v <;> rw [Queue.body] at r <;> omega

theorem Valid.checked (h : Valid p w n z) (l : w.length≤n)
    (a : some b=(Retry.tape p w n).head?) :
    check z b=true ∧ check z (!b)=false := by
  rw [check,check,h.count,(h.current l).2]
  cases k : Retry.tape p w n with
  | nil => simp [k] at a
  | cons x v =>
    simp only [k,List.head?_cons,Option.some.injEq] at a
    subst x
    rw [Queue.body]
    cases b <;> simp <;> omega

open Locator.Probe (field)
variable {g : Nat}
local notation "F" => column (field p g w)

theorem clean (a : f.accept w) (h : Valid p w n z) (e : Retry.tape p w n≠[]) (g : Nat) :
    let x := (column (field p g w)) (date p g n)
    some (turn p g f z x).1=(Retry.tape p w n).head? ∧
      Valid p w (n+1) (gate p g f z x) := by
  have y := step a h e g
  rw [query,h.count] at y
  dsimp only at y ⊢
  obtain ⟨v,r⟩ := y
  refine ⟨v,?_⟩
  dsimp only [gate]
  rw [if_neg]
  · exact r
  rintro (l|l|⟨l,u⟩)
  · exact h.good l
  · exact l (r.count.trans (congrArg (·+1) h.count.symm))
  · exact Bool.false_ne_true (u.symm.trans (h.checked ((h.boundary a).mp l) v).1)

theorem flipped (p : CTS.Program) (g : Nat) (f : End.Code) (z : Nat) (x : Bool) :
    (turn p g f z (!x)).1= !(turn p g f z x).1 := by
  dsimp only [turn,bit]
  split <;> simp

theorem reject (a : f.accept w) (h : Valid p w n z) (e : Retry.tape p w n≠[])
    (l : w.length≤n) (g : Nat) :
    gate p g f z (!(column (field p g w) (date p g n)))=2 := by
  have t := (clean a h e g).1
  dsimp only [gate]
  rw [if_pos]
  exact Or.inr (Or.inr ⟨(h.boundary a).mpr l,by rw [flipped]; exact (h.checked l t).2⟩)

end Rule30.DoubleRelay.Bobbin.Track.Solo
