import Rule30.PentaTollEastStrikeGridFifoCadenceNeedle

/-! Neither 00100 nor 11011 occurs on any speed-one eastward
diagonal of any Rule 30 orbit. A recording of the timing word must
cross a change of ray in each of its two five-bit halves. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
open Packet (Has evolve)
open Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 1500

def half (b : Bool) (i : Nat) := if i=2 then !b else b

theorem excluded : ∀z : Fin 512,∀b : Bool,
    ¬∀i : Fin 5,(evolve z.val i.val).testBit 0=half b i.val := by decide +kernel

theorem straight (x : Row) (j : Int) (b : Bool) :
    ¬∀i : Fin 5, Ruler.frame x i.val j=half b i.val := by
  let w := pack (fun i => x (j+i)) 9
  have h : Has x j 9 w := by
    intro i q
    simp only [w,pack_bit,decide_eq_true q,Bool.true_and]
  intro e
  apply excluded ⟨w,pack_lt _ _⟩ b
  intro i
  have a := (h.after i.val (m:=1) (by omega)) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  exact a.trans (e i)

def sample (f : Nat → Int) (x : Row) (t : Nat) := Ruler.frame x t (f t)
def seen (g : Bits) (t : Nat) := ∀i : Nat,i<10 → g (t+i)=word i
def jump (f : Nat → Int) (t : Nat) := f t≠f (t-1)

theorem necessary (f : Nat → Int) (x : Row) (t : Nat) (b : Bool)
    (h : ∀i : Fin 5,sample f x (t+i.val)=half b i.val) :
    ∃u,t<u ∧ u≤t+4 ∧ jump f u := by
  apply Classical.byContradiction
  intro no
  have e (i : Nat) (l : i<5) : f (t+i)=f t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a : ¬jump f (t+(i+1)) := fun c => no ⟨_,by omega,by omega,c⟩
      rw [jump,show t+(i+1)-1=t+i by omega] at a
      exact (Classical.byContradiction a).trans (ih (by omega))
  apply straight (Ruler.frame x t) (f t) b
  intro i
  have r := h i
  rwa [sample,e _ i.isLt,Ruler.add] at r

theorem twice (f : Nat → Int) (x : Row) (t : Nat) (h : seen (sample f x) t) :
    (∃u,t<u ∧ u≤t+4 ∧ jump f u) ∧
    (∃v,t+5<v ∧ v≤t+9 ∧ jump f v) := by
  constructor
  · exact necessary f x t true (fun i => (h i.val (by omega)).trans
      ((by decide : ∀j : Fin 5, word j.val=half true j.val) i))
  apply necessary f x (t+5) false
  intro i
  rw [Nat.add_assoc,h _ (by omega)]
  exact (by decide : ∀j : Fin 5, word (5+j.val)=half false j.val) i

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
