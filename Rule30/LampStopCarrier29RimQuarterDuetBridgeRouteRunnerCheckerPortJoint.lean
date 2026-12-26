import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPort

/-! Keep the full four-digit transmission and connect its common-date
threshold output to freely chosen western cells on the same trajectory. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

variable {x : Row} {n m : Nat} {p q : Bool} {s : RingScan.Tape}

def inlet (p q : Bool) (s : RingScan.Tape) :=
  install (ops p q) (source (prepared (entry s)))

theorem leading (p q : Bool) (s : RingScan.Tape) :
    Agree (inlet p q s) (supply p q) 18985 := by
  have a : Agree (entry s) field 13 := fun _ l => if_pos l
  have b := (a.undo (wave 453)).join converter.testBit 589
  have c := (b.prep (Carrier29.word false 5) 715 (Rearm.carrier 10 976)).join
    (Carrier29.word false 0).testBit 715
  have e := localDebit c (ops p q) 0
  rw [(plan p q).2.2] at e
  exact e

/-- A partial clock suffices. Both the early threshold and the eventually
arriving four-digit word are present on this same orbit. -/
theorem dual (h : Machine x n (88*m) (inlet p q s)) :
    let a := both x n (88*m)
    a=(p&&q) ∧
    Strip (frame x (stamp m a)) (n+18972) 13 (result m a) ∧
    frame x 13711 (-↑(n+18984:Nat))=high m a ∧
    West (frame x 13711) (n+18985)=s := by
  have u : Agree (West x n) (supply p q) 18985 := by rw [h.west];exact leading _ _ _
  have z := Partial.finish (x:=x) (n:=n) (k:=88*m) (s:=supply p q) (m:=18985)
    ⟨h.space,h.live,u⟩
  have a : both x n (88*m)=(p&&q) := by
    rw [both,Ruler.same (localCopy u) _ _ (by omega)]
    exact (gated z).1
  have y := (update (u:=ops p q) (s:=source (prepared (entry s))) h).2
  obtain ⟨w,d,t⟩ := plan p q
  rw [w,d,t] at y
  obtain ⟨c,g⟩ := convert (k:=k m (p&&q)) y
  have b := receive c (by omega) g
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_assoc n,Nat.add_assoc n,
    Nat.add_assoc n] at b
  dsimp only
  rw [a]
  refine ⟨rfl,?_,b⟩
  have f := transmitted z
  intro i l
  change frame x _ (-↑(n+18972+i:Nat))=_
  rw [Ruler.same (localCopy u) _ _ (by omega)]
  exact f i l

/-- Standard arbitrary word length, plus blocks of 2,233 neutral slots.
Each such block stores 427 more units without changing the launch epoch. -/
def slots (w : List Bool) (j : Nat) := pins w ++ List.replicate (2233*j) false
def count (w : List Bool) (j : Nat) := 427*j+w.count true
def row (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :=
  Wall.startFrom (pins w).length (inlet p q s) (slots w j)
def event (w : List Bool) := origin w+13711
def mark (w : List Bool) : Int := ↑(event w)-18986
def probe (w : List Bool) (j : Nat) := origin w+(4329+29*(88*count w j))
def command (w : List Bool) (j : Nat) (x : Row) := run x (probe w j) (↑(probe w j)-5891)

theorem start (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :
    Machine (frame (row w j p q s) (origin w)) 2 (88*count w j) (inlet p q s) := by
  have e := Wall.launchFrom (L:=(pins w).length) (j:=11*j) (inlet p q s) (slots w j)
    (by simp [slots];omega)
  rw [show (slots w j).count true=88*w.count true by
    simp [slots,pins,Rim.tally,List.count_append,List.count_replicate],
    show 3416*(11*j)+88*w.count true=88*count w j by unfold count;omega] at e
  exact e

theorem execute (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :
    let x := row w j p q s
    let a := command w j x
    let m := count w j
    a=(p&&q) ∧
    Strip (frame x (origin w+stamp m a)) 18974 13 (result m a) ∧
    run x (event w) (mark w)=high m a ∧ West (frame x (event w)) 18987=s := by
  have h := dual (start w j p q s)
  dsimp only at h ⊢
  have u : both (frame (row w j p q s) (origin w)) 2 (88*count w j)=
      command w j (row w j p q s) := by
    rw [both,←Ruler.add,Ruler.frame,command,probe]
    congr 1
  rw [u,←Ruler.add,←Ruler.add] at h
  have z := h.2.2.1
  rw [Ruler.frame] at z
  rw [show -↑(2+18984:Nat)+↑(origin w+13711:Nat)=mark w by unfold mark event;omega] at z
  exact ⟨h.1,h.2.1,z,h.2.2.2⟩

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
