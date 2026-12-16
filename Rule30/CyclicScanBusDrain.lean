import Rule30.CyclicScanVoteChain
import Rule30.ForwardLoomBraidLogic

/-! Recover a Braid result with a completely free western continuation.
A low final pin exposes the complement. The eastern exterior is arbitrary. -/
namespace Rule30.CyclicScan.Bus
open ForwardLoom.Braid HiddenTile
open Vote (Ready evolve)
set_option Elab.async false

/-- The moving pair is the same before the decision reaches the western edge. -/
def trace (p : Bool) (t : Nat) := evolve (18+p.toNat) t % 4
def outlet (p : Bool) (j : Int) (y : Row) : Row := Restart.under (trace p) (j-4) 4 y

theorem checked : ∀ p e : Bool,
    (∀ t : Fin 4, evolve (18+p.toNat+256*e.toNat) t.val % 4=trace p t.val) ∧
    evolve (18+p.toNat+256*e.toNat) 4 % 2=(if p then e else !e).toNat := by decide +kernel

variable {x y : Row} {j : Int} {e p : Bool}

theorem packet (h : Block (view x (j-8)) ⟨e,true,false,p⟩) (t : Nat) :
    Strip (Ruler.frame x t) (j-8) (9-2*t) (evolve (18+p.toNat+256*e.toNat) t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    have a : ∀ f : Bool, State.word ⟨f,true,false,p⟩=18+p.toNat+256*f.toNat := by cases p <;> decide
    intro i l
    rw [evolve,←a]
    have b := h i l
    rw [Int.zero_add] at b
    exact b.symm
  | succ t ih =>
    rw [show 9-2*(t+1)=9-2*t-2 by omega]
    exact ih.next

/-- All sites below the live output may be specified in advance. -/
theorem drain (h : Block (view x (j-8)) ⟨e,true,false,p⟩)
    (l : ∀ i<j-8, x i=outlet p j y i) :
    (∀ i<j-4, run x 4 i=y i) ∧ run x 4 (j-4)=(if p then e else !e) := by
  constructor
  · apply Restart.realized (j:=j-4) (t:=0) (d:=4) (c:=trace p)
    · intro i k
      rw [run,l _ (by omega),outlet]
    intro t k
    rw [show j-4-↑(4:Nat)-↑(0:Nat)=j-8 by omega,Nat.zero_add]
    exact (packet h t).trim (by omega) ((checked p e).1 ⟨t,k⟩)
  have v := (packet h 4).trim (m:=1) (by decide) (q:=(if p then e else !e).toNat) (checked p e).2
  have b := v 0 (by decide)
  change run x 4 (j-8+↑(0:Nat)+↑(4:Nat))=(if p then e else !e).toNat.testBit 0 at b
  rw [show j-8+↑(0:Nat)+↑(4:Nat)=j-4 by omega] at b
  exact b.trans (by cases p <;> cases e <;> decide)

end Rule30.CyclicScan.Bus
