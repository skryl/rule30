import Rule30.MovingReelShortData

/-! Check a run of commands backwards from any certified western
word. Each step tests the stationary sample inside that strip. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)

def scan (k b j : Nat) : List Op → Nat → Nat → Nat → Nat → Bool
  | [],w,i,z,_ => (w==k) && (i==j) && agree k z b
  | o::os,w,i,z,u =>
    decide (o.width≤w ∧ o.ticks≤i ∧ i+o.ticks≤w) &&
    agree o.width (z>>>(w-o.width)) o.bits &&
    probe i z u o.ticks &&
    scan k b j os (w-o.width) (i-o.ticks) (evolve z o.ticks) (u>>>o.ticks)

theorem readback {x y : Row} {ops : List Op} {w i z u k b j : Nat}
    (safe : Safe ops) (h : scan k b j ops w i z u=true) (l : LeftEq x (programRow ops y))
    (a : Has y (-↑k) k b) :
    Has x (-↑w) w z ∧ ∀r : Nat,r+j<i → u.testBit r=run x r (-↑w+i) := by
  induction ops generalizing x w i z u with
  | nil =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,b⟩ := h
    have q := a.replace (m:=w) (b:=z) (by omega) (by
      rw [agree] at b ⊢
      exact beq_iff_eq.mpr (beq_iff_eq.mp b).symm)
    refine ⟨?_,by intro;omega⟩
    intro j g
    exact (q j g).trans (l _ (by omega)).symm
  | cons o os ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨g,p,m⟩,code⟩,data⟩,rest⟩ := h
    have c := safe o (by simp)
    obtain ⟨cmd,remain⟩ := readied c (y:=programRow os y) l
    have q := ih (fun v z => safe v (by simp [z])) rest remain
    have start := prefixBack c cmd g code q.1
    refine ⟨start,?_⟩
    intro r t
    by_cases f : r<o.ticks
    · exact measured data p m start f
    have v := q.2 (r-o.ticks) (by omega)
    rw [Nat.testBit_shiftRight,throughTurn,show o.ticks+(r-o.ticks)=r by omega,
      show -↑(w-o.width:Nat)+↑(i-o.ticks:Nat)+(o.ticks:Int)-↑o.width= -↑w+i by omega] at v
    exact v

end Short
end Retry
end Rule30.MovingReel
