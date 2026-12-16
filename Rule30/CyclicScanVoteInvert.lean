import Rule30.CyclicScanVoteChain

/-! A single step realizes Boolean negation behind the same guard.
Together with the vote this permits a signed output with arbitrary
prescribed western continuation. -/
namespace Rule30.CyclicScan.Vote
open HiddenTile Ruler
set_option Elab.async false

def complement (j : Int) (y : Row) : Row := fun i =>
  if i<j-3 then Restart.under (fun _ => 3) (j-2) 1 y i else true

theorem complement.reserve (j : Int) (y : Row) : complement j y (j-2)=true := by
  rw [complement,if_neg (by omega)]

variable {x y : Row} {j : Int} {e : Bool}

theorem Ready.invert (h : Ready x j (complement j y) e) :
    Ready (run x 1) (j-1) y (!e) := by
  have a : x (j-2)=true := (h.1 _ (by omega)).trans (complement.reserve j y)
  have b : x (j-3)=true := by rw [h.1 _ (by omega),complement,if_neg (by omega)]
  have g : ∀ i<j-2,run x 1 i=y i := by
    apply Restart.realized (j:=j-2) (t:=0) (d:=1) (c:=fun _ => 3)
    · intro i l
      rw [run,h.1 _ (by omega),complement,if_pos (by omega)]
    intro t l
    rw [show t=0 by omega,Nat.zero_add,origin]
    intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [show j-2-↑(1:Nat)-↑(0:Nat)+↑(0:Nat)=j-3 by omega,b];rfl
    rw [show j-2-↑(1:Nat)-↑(0:Nat)+↑(1:Nat)=j-2 by omega,a];rfl
  refine ⟨fun _ l => g _ (by omega),?_,?_⟩
  · rw [show j-1-1=j-2 by omega,run,run,Rule30.step,show j-2-1=j-3 by omega,b,a]
    simp [localRule]
  rw [run,run,Rule30.step,show j-1-1=j-2 by omega,a,h.2.1,Int.sub_add_cancel,h.2.2]
  cases e <;> rfl

def terminal (negate : Bool) (j : Int) (y : Row) :=
  if negate then complement j y else y
def input (negate : Bool) (p : Pins) (z : Row) (j : Int) :=
  lay j p (terminal negate (j-15) z)

theorem Ready.gate {negate : Bool} {p : Pins}
    (h : Ready x j (input negate p y j) e) (r : y (j-15-↑negate.toNat-2)=true) :
    Ready (run x (15+negate.toNat)) (j-15-↑negate.toNat) y
      (majority p.1 p.2 e ^^ negate) := by
  cases negate with
  | false =>
    simp only [Bool.toNat_false,Int.natCast_zero,Int.sub_zero,Nat.add_zero,
      Bool.xor_false] at *
    exact h.step r
  | true =>
    rw [run_add,Bool.xor_true]
    exact (Ready.step (p:=p) (y:=complement (j-15) y) h (complement.reserve _ _)).invert

end Rule30.CyclicScan.Vote
