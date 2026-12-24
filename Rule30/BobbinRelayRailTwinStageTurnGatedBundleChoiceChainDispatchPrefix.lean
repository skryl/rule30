import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatch

/-!
Literal input patch and exact exterior alignment. The table does not
contribute a single bit to the finite input patch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Dispatch
open Two.Residue (Machine)
open Balanced (Room bank scale beat sampleStage linePort bounded wire channels)

open Balanced (period)

variable {M : Machine} {G i k s z : Nat}

theorem record (u : Flow.Program) (j : Nat) (l : z<Flow.size (u s)) :
    Flow.film u j (Flow.distance u s+z)=Flow.block (u s) (Flow.state u j s != 0) z := by
  change drop (Flow.film u j) (Flow.distance u s) z=_
  rw [Flow.tailAt,Flow.splitFilm,Flow.emit,Rec.concat,Flow.after,Nat.zero_add,if_pos l]

theorem filler (M : Machine) (l : s≤Balanced.base G i)
    (v : z<Flow.distance (bank blank G) s) :
    Flow.film (script M G i) (Balanced.base G i) z=
    Flow.film (bank blank G) (Balanced.base G i) z := by
  induction s with
  | zero => rw [Flow.distance] at v;omega
  | succ s ih =>
    by_cases a : z<Flow.distance (bank blank G) s
    · exact ih (by omega) a
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    rw [Flow.distance] at v
    have c := Nat.lt_of_add_lt_add_left v
    have t : script M G i s=bank blank G s := if_pos (by omega)
    have e : Flow.distance (script M G i) s=Flow.distance (bank blank G) s := by
      rw [(Tag.Return.motion ..).2,(Tag.Return.motion ..).2,before M (by omega)]
    have b := record (script M G i) (Balanced.base G i) (s:=s) (z:=r) (by rw [t];exact c)
    rw [e,t] at b
    rw [b,record _ _ c,(early _ (show s≤Balanced.base G i by omega)).1,
      (early _ (show s≤Balanced.base G i by omega)).1]

theorem leftPatch (g : 2≤G) (M : Machine) (l : z<period G i) :
    start M G i (407-↑z)=Flow.film (bank blank G) (Balanced.base G i) z := by
  rw [start,Joint.west]
  exact filler M (Nat.le_refl _) (by rw [(Balanced.span (enough g) i).2];exact l)

/-- Absolute alignment with precisely the unshifted periodic table.
Both the filler length and its contents are independent of the table. -/
theorem exterior (h : Room M G) (g : 2≤G) (i z : Nat) :
    start M G i (407-↑(period G i+z : Nat))=Flow.film (bank M G) 0 (period G i+z) := by
  have a := aligned h g (Nat.le_refl (Balanced.base G i))
  have t : Flow.distance (script M G i) (Balanced.base G i)=
      Flow.distance (bank M G) (Balanced.base G i) := by
    rw [(Tag.Return.motion ..).2,(Tag.Return.motion ..).2,a.2.2]
  have b := Flow.tailAt (script M G i) (Balanced.base G i) (Balanced.base G i)
  rw [t,past M (Nat.le_refl _),a.1,←Flow.tailAt,(Balanced.span h i).2] at b
  rw [start,Joint.west]
  exact congrFun b z

theorem rightPatch (M : Machine) (G i q : Nat)
    (l : q<Joint.length (charge G*i) (Balanced.base G i)) :
    start M G i (↑(Joint.length (charge G*i) (Balanced.base G i)+407 : Nat)-↑q)=
      Joint.dataWord (charge G*i) (Balanced.base G i) q :=
  Joint.wordAt _ _ _ _ l

theorem east (M : Machine) (G i : Nat) (z : Int)
    (l : ↑(12186+2932*Joint.width (charge G*i) (Balanced.base G i) : Nat)<z) :
    start M G i z=false := Joint.east _ _ _ _ l

end Dispatch

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
