import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleLow
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleHigh

/-!
The same 833 rays act on either marker and on any number of
pulses. The marker is complemented, and the complemented bit
is also added to the pulse count. An eleven-trit lead and five
baseline pulses are shared by the two cases.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Cycle
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

variable {x p s : Tape} {n i : Nat} {a b : Bool} {g : Nat}

theorem base (h : At x n (mark b)) (v : Window x n 833 plate) :
    At x (n+833) (lead++line (!b) (5+(!b).toNat)) := by
  cases b
  · exact provenFor lastFive_ok (s:=pathHigh) (w:=bits) h v checkedHigh
  · exact provenFor lastFive_ok (s:=pathLow) (w:=bits) h v checkedLow

def Restoring (p : Tape) : Prop :=
  walk pulse p 833=wing ∧ ∀ j : Fin 833,fillTrace pulse p j.val=p j.val

theorem carryAll (h : At x n (line b i)) (v : Window x n 833 p)
    (r : Restoring p) (start : ∀ {y : Tape},At y n (mark b) → Window y n 833 p →
        At y (n+833) (lead++line a g)) :
    At x (n+833) (lead++line a (i+g)) := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add];exact start h v
  | succ i ih =>
    obtain ⟨u,z⟩ := extra h
    have t : At x (n+833) wing := (v.sweep u).trans r.1
    rw [Nat.succ_add]
    exact t.extend (b:=lead++line a (i+g)) (ih z (v.cycle u r.2))

theorem across (h : At x n (line b i)) (w : Window x n 833 plate) :
    At x (n+833) (lead++line (!b) (i+5+(!b).toNat)) := by
  rw [Nat.add_assoc]
  exact carryAll h w cycle base

def trim := lead++(pulse++(pulse++(pulse++(pulse++pulse))))
def prepare (p s : Tape) := Rec.concat p 833 (fillTrace trim s)

theorem spend (h : At x n (lead++line a (i+5+g))) (e : drop x n=fillTrace trim s) :
    At (passes x 86) n (line a (i+g)) ∧ drop (passes x 86) n=s := by
  rw [show i+5+g=i+g+5 by omega] at h
  have r : At x n (trim++line a (i+g)) := h
  exact ⟨r.take.2,restore trim r.take.1 e⟩

theorem selected (h : At x n (line b i)) (e : drop x n=prepare plate s) :
    At (passes x 86) (n+833) (line (!b) (i+(!b).toNat)) ∧
    drop (passes x 86) (n+833)=s := by
  have w : Window x n 833 plate := fun j l => (congrFun e j).trans (if_pos l)
  exact spend (across h w) (by rw [Rec.split,e,prepare,Rec.tail])

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Cycle
