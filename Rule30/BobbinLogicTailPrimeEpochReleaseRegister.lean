import Rule30.BobbinLogicTailPrimeEpochReleaseCarrier

/-!
A computed formula enters one of the two registers. The other
operand and the entire western pulse program can be chosen without
knowing the formula assignment. The first gate and every subsequent
gate of any finite schedule run on the very same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace West
set_option maxHeartbeats 600000

variable {α : Type}

def goal (qs : List Commands.Op) (a : Bool) :=
  (Rule30.Register.encoder (fun _ => qs)).row [a,false]
def setup (r : Formula α) (qs : List Commands.Op) (a : Bool) (v : α → Bool) :=
  row r (goal qs a) v

private theorem staged (qs : List Commands.Op) (a : Bool) :
    Rule30.Register.Ready (goal qs a) qs 0 (Rule30.Register.word a false) :=
  Rule30.Register.initial (fun _ => qs) [] a false

private theorem inject (a b : Bool) (i : Fin 8) :
    (if (i.val:Int)+1=8 then (Rule30.Register.word a false).testBit i.val ^^ b
      else (Rule30.Register.word a false).testBit i.val)=(Rule30.Register.word a b).testBit i.val := by
  decide +revert +kernel

private theorem issue_of (qs : List Commands.Op) (a b : Bool) (x : Row)
    (g : Carrier.Agree 8 x (marked (goal qs a) b)) :
    Rule30.Register.Ready x qs 0 (Rule30.Register.word a b) := by
  constructor
  · intro j l
    rw [g j (by omega),marked,if_neg (by omega)]
    exact (staged qs a).left j l
  intro i l
  rw [g (↑i+1) (by omega),marked,(staged qs a).data i l]
  exact inject a b ⟨i,l⟩

theorem issue (r : Formula α) (qs : List Commands.Op) (a : Bool) (v : α → Bool) :
    Rule30.Register.Ready (Carrier.ray (setup r qs a v) (start r)) qs 0
      (Rule30.Register.word a (r.eval v)) :=
  issue_of qs a (r.eval v) _ (reach r (goal qs a) v)

theorem layout (r : Formula α) (qs : List Commands.Op) :
    let n := 28*(qs.length+start r)
    (∀a v j, j≤-↑n → setup r qs a v j=Carrier.background j) ∧
    (∀a v j, -delta r<j → setup r qs a v j=false) ∧
    ∀j, (∃p : Rule30.Complexity.Positive.Pin α,
      ∀a v,setup r qs a v j=Rule30.Complexity.Positive.load v p) ∨
      (∃f : Bool → Bool, ∀a v,setup r qs a v j=f a) := by
  refine ⟨?_,fun a v j l => east r _ v j l,?_⟩
  · intro a v j l
    have h : Commands.Tail (goal qs a) qs.length 0 := by
      intro i hi
      exact ((staged qs a).left (-↑i) (by omega)).trans (Commands.tail qs 0 i hi)
    obtain ⟨i,rfl⟩ : ∃i : Nat,j= -↑i := ⟨(-j).toNat,by omega⟩
    have g := west r h v i (by omega)
    rw [Commands.edge,Carrier.ray,Int.ofNat_zero,Int.sub_zero,Rule30.run] at g
    exact g
  intro j
  rcases projection r (goal qs) j with ⟨p,h⟩|⟨f,h⟩
  · exact Or.inl ⟨p,fun a v => h v a⟩
  exact Or.inr ⟨f,fun a v => h v a⟩

theorem execute (r : Formula α) (gs rest : List (Fin 16)) (a : Bool) (v : α → Bool) :
    let x := setup r (Rule30.Register.sequence (gs++rest)) a v
    let n := (Rule30.Register.sequence gs).length
    let out := Rule30.Register.effect gs a (r.eval v)
    Rule30.Register.Ready (Carrier.ray x (start r+n)) (Rule30.Register.sequence rest) n (Rule30.Register.word out.1 out.2) := by
  have h := issue r (Rule30.Register.sequence (gs++rest)) a v
  rw [Rule30.Register.sequence,List.flatMap_append] at h
  have g := h.run
  rw [Nat.zero_add,←Carrier.add] at g
  dsimp only
  rw [←Rule30.Register.compose]
  unfold Rule30.Register.sequence
  rw [List.flatMap_append]
  exact g

theorem results (r : Formula α) (gs rest : List (Fin 16)) (a : Bool) (v : α → Bool) :
    let x := setup r (Rule30.Register.sequence (gs++rest)) a v
    let t := start r+(Rule30.Register.sequence gs).length
    let out := Rule30.Register.effect gs a (r.eval v)
    Rule30.run x t (3-↑t)=out.1 ∧ Rule30.run x t (8-↑t)=out.2 := by
  have h := (execute r gs rest a v).data
  exact ⟨h.first,h.result⟩

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
