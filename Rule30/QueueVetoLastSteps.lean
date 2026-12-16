import Rule30.QueueVetoLast

/-! Four physical tag commands per input command. At offsets
0, 1, 2 and 3 the leading bits are 10, 0b, b0 and 01.
Only the last surviving marker loses its next low bit. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192

variable (p : Program) (i : Fin p.size)
def stage (k : Nat) (w : Word) : Config (expand p) := ⟨phase p i k,w⟩

theorem advance (k : Nat) (b : Bool) (v : Word) :
    next (stage p i k (b::v))=
      stage p i (k+1) (if b then v++(expand p).rules (phase p i k) else v) := by
  unfold stage
  rw [←pushed]
  rfl

theorem one (w : Word) : next (lift (p:=p) ⟨i,w⟩)=stage p i 1 (code w) := by
  change next (stage p i 0 (true::code w))=_
  rw [advance,silent]
  simp

theorem two (b : Bool) (v : Word) :
    next (next (lift (p:=p) ⟨i,b::v⟩))=stage p i 2 (b::false::true::code v) := by
  rw [one,code,advance];rfl

def append (b : Bool) (v : Word) := if b then v++p.rules i else v

theorem three (b : Bool) (v : Word) :
    next (next (next (lift (p:=p) ⟨i,b::v⟩)))=
      stage p i 3 (false::true::code (append p i b v)) := by
  rw [two,advance,active]
  cases b <;> simp [append,join]

theorem four (b : Bool) (v : Word) :
    next (next (next (next (lift (p:=p) ⟨i,b::v⟩))))=
      lift (next (p:=p) ⟨i,b::v⟩) := by
  rw [three,advance]
  change (⟨phase p i 4,true::code (append p i b v)⟩ : Config (expand p))=_
  rw [wrap]
  rfl

theorem path_next (w : Word) (j : Nat) :
    path p w (j+1)=next (path p w j) := successor _ _ _

theorem path_zero (w : Word) : path p w 0=lift (initial p w) := by
  have h : phase p (initial p w).phase 0=(initial (expand p) (input w)).phase := by
    apply Fin.ext
    exact Nat.zero_mod _
  rw [lift,h];rfl

theorem path_lift {w : Word} {j : Nat} (h : live p w j) :
    path p w (4*j)=lift (state p w j) := by
  induction j with
  | zero => exact path_zero p w
  | succ j ih =>
    rw [Nat.mul_succ,path_next,path_next,path_next,path_next,
      ih (fun i v => h i (by omega)),successor]
    have r := h j (Nat.lt_succ_self _)
    cases f : state p w j with
    | mk a t =>
      rw [f] at r
      cases t
      · exact False.elim (r rfl)
      exact four _ _ _ _

end Rule30.QueueVeto.Last
