import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeBoard

/-!
Every cell on the unmodified initial board is an unsigned
literal or a constant. The board contains every requested stage,
including those following the observation point.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

namespace Header

theorem literal (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) (j : Nat) :
    h.board r v w (-↑((finish h.point v).wall+(5850*j+1323):Nat))=
      Positive.load r (Motion.Input.slot w j).2 := by
  rw [h.aligned]
  exact Motion.Input.input r [] [] w j

theorem project (h : Header α) (v : Program α) (w : Block α) (z : Int) :
    ∃p : Pin α,∀r,h.board r v w z=Positive.load r p := by
  by_cases e : 0<z
  · exact ⟨.z,fun r => h.east r v w _ e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases l : i<h.point.wall
  · obtain ⟨p,q⟩ := h.wire i l
    exact ⟨p,fun r => (h.negative r v w i).trans (q r _)⟩
  by_cases k : i<(finish h.point v).wall
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    obtain ⟨p,q⟩ := (Patch.all h.point v).wire j (by omega)
    exact ⟨p,fun r => (h.negative r v w _).trans ((congrFun (h.tail r _) j).trans (q r _))⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
  obtain ⟨p,q⟩ := Motion.Input.wire [] [] w (-↑(Flag.wall ([] : Tally.Program α) []+j:Nat))
  exact ⟨p,fun r => (h.aligned r v w j).trans (q r)⟩

theorem projection (h : Header α) (v : Program α) (w : Block α) :
    ∃p : Int → Pin α,∀r z,h.board r v w z=Positive.load r (p z) :=
  ⟨fun z => Classical.choose (h.project v w z),
    fun r z => Classical.choose_spec (h.project v w z) r⟩

theorem boot (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) :
    AtPoint (steps (h.initial r v w) h.point.tick) h.point (h.choice r)
      (path r h.point v (lastTape r w)) := by
  rw [initial,finalLatch,grouped]
  exact h.start _ _

theorem visit (h : Header α) (r : α → Bool) (u v : Program α) (w : Block α)
    (e : safe r (h.choice r) u) :
    let p := finish h.point u
    AtPoint (steps (h.initial r (u++v) w) p.tick) p (result r (h.choice r) u)
      (path r p v (lastTape r w)) := by
  have q := h.boot r (u++v) w
  rw [path_append] at q
  exact q.follow h.valid e

end Header

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
