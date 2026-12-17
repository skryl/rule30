import Rule30.BobbinLogicTrial
import Rule30.DoubleRelayBobbinTrackFixed

/-! A lower bound for direct simulation of the eight-phase queue
by the original five rules. Each possible representation change
and measurement sweep counts as one option. The choice may depend
on the whole input. No computation by a reader is involved. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def target (p : CTS.Program) (n : Nat) (w : Word) :=
  (iterateSource CTS.next (CTS.initial p w) (8*n)).tape

/-- Only ordinary Weave input letters are required when both=false. -/
def Inputs (both : Bool) (h n : Nat) (w : Word) :=
  w.length=24*n*5^h ∧ (both=true ∨ ∃v,w=Weave.input v)

/-- Distinct choices are counted even if only isolated sweep dates
are allowed. The length of the controller can depend on h and n. -/
theorem options (P : Word) (both : Bool) (h n : Nat) (cs : List (Change × Nat))
    (limit : ∀c∈cs,c.2≤h)
    (ok : ∀w,Inputs both h n w →
      ∃c∈cs,c.1.realizes c.2 w (target (Shape.table P) n w)) :
    radix both^n≤cs.length := by
  apply capacity (radix both^n) (radix both^(n+n)) cs (fun c i j =>
    c.1.realizes c.2 (trial both h n i j) (result both h n i j))
    (Nat.le_of_eq (Nat.pow_add ..).symm) (fun c l => grid c.1 both h n c.2 (limit c l))
  intro i _ j _
  have test : Inputs both h n (trial both h n i j) := by
    refine ⟨width ..,?_⟩
    cases both
    · exact .inr (restricted ..)
    · exact .inl rfl
  obtain ⟨c,e,g⟩ := ok _ test
  rw [target,outcome] at g
  exact ⟨c,e,g⟩

def Fits (cs : List Change) (p : CTS.Program) (h n : Nat) (w : Word) :=
  ∃c∈cs,∃k,k≤h ∧ c.realizes k w (target p n w)

theorem budget (P : Word) (both : Bool) (h n : Nat) (cs : List Change)
    (ok : ∀w,Inputs both h n w → Fits cs (Shape.table P) h n w) :
    radix both^n≤cs.length*(h+1) := by
  rw [←List.length_range (n:=h+1),←pairs.size]
  apply options P both h n
  · rintro ⟨_,k⟩ e
    exact Nat.le_of_lt_succ (List.mem_range.mp (pairs.mem.mp e).2)
  intro w a
  obtain ⟨c,l,k,r,g⟩ := ok w a
  exact ⟨(c,k),pairs.mem.mpr ⟨l,List.mem_range.mpr (Nat.lt_succ_of_le r)⟩,g⟩

/-- For every sweep budget and any collection of endpoint formats,
the lower bounds already hold at one common initial tape length.
The first family lies entirely inside the eight-bit Weave syntax. -/
theorem fixed (h n : Nat) (cs : List Change) :
    ((∀v,(Weave.input v).length=24*n*5^h → Fits cs Fixed.source h n (Weave.input v)) →
      2^n≤cs.length*(h+1)) ∧
    ((∀w : Word,w.length=24*n*5^h → Fits cs Fixed.source h n w) →
      4^n≤cs.length*(h+1)) := by
  constructor
  · intro ok
    apply budget Fixed.P false h n cs
    rintro w ⟨d,z|⟨v,rfl⟩⟩
    · contradiction
    exact ok v d
  intro ok
  exact budget Fixed.P true h n cs (fun w a => ok w a.1)

private theorem square (k : Nat) : (k+4)*(k+4)≤2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have x := Nat.mul_le_mul_right (k+4) (show 3≤k+4 by omega)
    rw [show k+1+4=k+4+1 by omega,Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

/-- Even an arbitrary linear total sweep allowance and any fixed
number of representation changes miss some legal input. Every
candidate collection may be chosen after seeing the common length. -/
theorem noLinear (count start cost : Nat) :
    ∃n,0<n ∧ ∀cs : List Change,cs.length≤count →
      ∃v,(Weave.input v).length=24*n*5^(start+cost*(8*n)) ∧
        ¬Fits cs Fixed.source (start+cost*(8*n)) n (Weave.input v) := by
  let k := count*(cost*8+(start+1))
  let n := k+4
  have pos : 0<n := by unfold n;omega
  refine ⟨n,pos,?_⟩
  intro cs few
  apply Classical.byContradiction
  intro no
  have high := (fixed (start+cost*(8*n)) n cs).1 (by
    intro v l
    exact Classical.byContradiction (fun bad => no ⟨v,l,bad⟩))
  have a : start+cost*(8*n)+1≤(cost*8+(start+1))*n := by
    rw [Nat.add_mul,←Nat.mul_assoc]
    have := Nat.le_mul_of_pos_right (start+1) pos
    omega
  have b := Nat.le_trans high (Nat.mul_le_mul few a)
  rw [←Nat.mul_assoc] at b
  have small : 2^n≤k*n := b
  exact Nat.not_lt_of_ge (Nat.le_trans (square k) small)
    (Nat.mul_lt_mul_of_pos_right (show k<n by unfold n;omega) pos)

end Rule30.ForwardLoom.Bobbin.Fifo.Block
