import Rule30.DoubleRelayBobbinTrackHeddleRippleRetry
import Rule30.DoubleRelayBobbinTrackHeddlePriorityResult

/-! Four independent priorities use the same guard. Every live bit
appears at the same stationary input, two turns before the established
site-8 reading. A one-cell veto leaves a new firing on the following turn. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open Packet
open Priority (Data Live site turn payload board)
set_option maxRecDepth 80000

def atTurn (j : Fin 4) := turn j-2

/-- The two unequal retry codes 00 and 11 both cause a release. -/
def echo (j : Fin 4) := decide (2≤j.val)

private def bits (a b c d : Bool) : Data := fun j =>
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def input (v : Data) (j : Fin 4) := Settle.rounds (payload v) (atTurn j)

private def correct (v : Data) (j : Fin 4) :=
  let q := input v j
  (aBit q && (bBit q == !v j)) &&
    (v j || ((aNext q == echo j) && (bNext q == echo j)))

set_option maxHeartbeats 4000000 in
private theorem checked : ∀a b c d : Bool,∀j : Fin 4, Live (bits a b c d) j →
    correct (bits a b c d) j=true := by decide +kernel

private theorem allCases (v : Data) (j : Fin 4) (g : Live v j) :
    correct v j=true := by
  have h : bits (v 0) (v 1) (v 2) (v 3)=v := by
    funext i
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  rw [←h] at g ⊢
  exact checked _ _ _ _ _ g

theorem installed (east : Row) (v : Data) : Guard (board east v) := by
  refine ⟨Priority.ready ..,?_⟩
  apply List.mem_singleton.mpr
  change word (board east v) 0 17=0x997a
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<17
  · rw [Center.word_bit _ _ l, Priority.common east v (fun _ => false) _ (by
      intro j
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
        simp [site] <;> omega)]
    by_cases d : i<2
    · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
    rw [board,Settle.patch,install,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show ((0:Int)+i-2).toNat=i-2 by omega]
    have q : ∀j : Fin 17,2≤j.val →
        (payload (fun _ => false)).testBit (j.val-2)=(0x997a:Nat).testBit j.val := by decide +kernel
    exact q ⟨i,l⟩ (by dsimp;omega)
  have s := Nat.pow_le_pow_right (by decide : 0<2) (show 17≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) s),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x997a<2^17) s)]

variable {v : Data} {j : Fin 4}

/-- No earlier physical contact has fired on a live test. -/
theorem live (east : Row) (g : Live v j) :
    ∀i<atTurn j,fired (visit (board east v) i)=false := by
  apply (installed east v).silent.mpr
  intro i l
  have b := Priority.bounds j
  rw [atTurn] at l
  refine Bool.eq_false_iff.mpr ?_
  intro h
  obtain ⟨k,_,z,u⟩ := (Priority.output east v i).mp h
  have r : ∀a b : Fin 4,turn a<turn b → a.val<b.val := by decide +kernel
  exact Bool.noConfusion (z.symm.trans (g k (r k j (by omega))))

def arrival (east : Row) (v : Data) (j : Fin 4) := visit (board east v) (atTurn j)

private theorem windowAt (east : Row) (v : Data) (j : Fin 4) :
    Has (arrival east v j) 2 35 (input v j) := by
  have b := Priority.bounds j
  exact Settle.throughRounds (Priority.ready east v)
    (Settle.launched 2806 (payload v) east).2 (atTurn j) 35 (by rw [atTurn];omega)

theorem transported (east : Row) (g : Live v j) :
    Guard (arrival east v j) ∧
    run (arrival east v j) 2 17=true ∧ run (arrival east v j) 8 17= !v j := by
  have h := (installed east v).through (live east g)
  obtain ⟨a,b⟩ := pair h.1 (windowAt east v j)
  have d := allCases v j g
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at d
  exact ⟨h,a.trans d.1.1,b.trans d.1.2⟩

theorem relay (east : Row) (g : Live v j) :
    fired (arrival east v j)= !v j ∧ run (arrival east v j) 11 14= !v j ∧
    run (arrival east v j) 33 2= !v j := by
  obtain ⟨h,a,b⟩ := transported east g
  rw [h.signal,h.transfer,fired,a,b]
  exact ⟨rfl,rfl,rfl⟩

theorem repeated (east : Row) (g : Live v j) (u : v j=false) :
    let z := retry (arrival east v j)
    Guard z ∧ run z 2 17=echo j ∧ run z 8 17=echo j ∧ fired z=true := by
  obtain ⟨h,a,b⟩ := transported east g
  rw [u,Bool.not_false] at b
  obtain ⟨m,n⟩ := retryPair h.1 (windowAt east v j) b
  have d := allCases v j g
  simp only [correct,Bool.and_eq_true,beq_iff_eq,u,Bool.false_or] at d
  have l := m.trans d.2.1
  have r := n.trans d.2.2
  refine ⟨h.retry a,l,r,?_⟩
  rw [fired,l,r]
  cases echo j <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
