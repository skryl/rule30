import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffLayout

/-!
The gate enable selected by the pair of preimages changes
one and only one initial bit. All earlier source and terminal
sites are independent of both operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Rule30.Complexity
open Positive (Pin)
open Cascade (Header)

namespace Duplex
variable {α : Type} {h : Header α} {p : Nat}


theorem same (a : Tuned h k p) (r : α → Bool) (d : Bool) (l : i<widthAt h p-2) :
    (device h k p d).shifted r i=(device h k p false).shifted r i := by
  by_cases e : i<h.boundary
  · obtain ⟨f,g⟩ := Cascade.Head.positive h.formula h.pins _ e
    exact (g r _).trans (g r _).symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  refine (congrFun ((device h k p d).cells r) i).trans (Eq.trans ?_
    (congrFun ((device h k p false).cells r) i).symm)
  by_cases u : i<48*p+18886
  · exact ((device h k p d).fixed _ u).trans ((device h k p false).fixed _ u).symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  refine ((device h k p d).pin i).trans (Eq.trans ?_ ((device h k p false).pin i).symm)
  cases d
  · rfl
  exact a.equal i (by unfold widthAt at l;omega)

theorem literal (a : Tuned h k p) (r : α → Bool) (d e : Bool) (z : Int) :
    board h k p r d e z=if z= -↑(widthAt h p-2:Nat) then d
      else board h k p r false e z := by
  split
  next u => rw [u];exact (inputs a r d e).1
  next u =>
    by_cases l : 0<z
    · rw [(frames h k p r d e).1 _ l,(frames h k p r false e).1 _ l]
    obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
    by_cases e1 : widthAt h p≤i
    · rw [(frames h k p r d e).2 _ e1,(frames h k p r false e).2 _ e1]
    by_cases e2 : i=widthAt h p-1
    · subst i;rw [(inputs a r d e).2,(inputs a r false e).2]
    have m : i<widthAt h p-2 := by unfold widthAt at *;omega
    rw [board,board,Kit.negative,Kit.negative,Kit.initial,Kit.initial,top,top,
      if_pos (by omega),if_pos (by omega)]
    exact same a r d m

theorem projection (a : Tuned h k p) (x y : Pin α) (z : Int) :
    ∃q : Pin α,∀r,board h k p r (Positive.load r x) (Positive.load r y) z=Positive.load r q := by
  by_cases e : z= -↑(widthAt h p-2:Nat)
  · exact ⟨x,fun r => by rw [literal a,if_pos e]⟩
  obtain ⟨q,g⟩ := (device h k p false).projection y z
  exact ⟨q,fun r => by rw [literal a,if_neg e];exact g r⟩

end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
