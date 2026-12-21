import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateInput

/-!
A finite input between fixed backgrounds. Every score and signed-block
literal appears uncomplemented. All remaining initial cells are constant
across assignments.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

namespace Reader

def initial (h : Reader α) (r : α → Bool) (v : Series α) (w : Cascade.Block α) :=
  steps (h.feed r (lane r h.point v (Cascade.supply r w))) 2
def board (h : Reader α) (r : α → Bool) (v : Series α) (w : Cascade.Block α) :=
  RingScan.row (h.initial r v w)
def left (h : Reader α) (v : Series α) (w : Cascade.Block α) :=
  (finish h.point v).wall+5850*w.length

variable (h : Reader α) (r : α → Bool) (v : Series α) (w : Cascade.Block α)

theorem east (z : Int) (e : 0<z) : h.board r v w z=false := RingScan.blank _ _ e

theorem negative (i : Nat) : h.board r v w (-↑i)=h.initial r v w i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]

theorem ahead (u : Series α) :
    drop (h.initial r (u++v) w) (finish h.point u).wall=
      fillTrace Switch.two (lane r (finish h.point u) v (Cascade.supply r w)) := by
  have q := (cost h.point u).2
  rw [initial,lane_append,←Nat.add_sub_of_le q,Rec.split,h.tail]
  exact (all h.point u).past r _

theorem compact (i : Nat) (e : i<h.head.pins.length) :
    h.board r v w (-↑(Flag.Stem.width h.head.formula+(232*i+21):Nat))=
      Positive.load r (Start.lookup h.head.pins i) := by
  rw [negative,initial,feed,Cascade.Head.card _ _ _ _ _ _ e (by decide),if_pos rfl]

theorem pin (u : Series α) (q : Instruction α) (j : Nat) (e : j<q.ops.length) :
    h.board r (u++q::v) w (-↑((finish h.point u).wall+(5850*j+1323):Nat))=
      Positive.load r q.ops[j].2 := by
  rw [negative]
  exact (congrFun (h.ahead r (q::v) w u) (5850*j+1323)).trans (Cascade.literal r q.ops _ _ e)

theorem aligned (j : Nat) :
    h.board r v w (-↑((finish h.point v).wall+j:Nat))=
      Motion.Input.board r [] [] w (-↑(Flag.wall ([] : Tally.Program α) []+j:Nat)) := by
  have q := h.ahead r [] w v
  rw [List.append_nil] at q
  rw [negative,Motion.Input.board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(Flag.wall ([] : Tally.Program α) []+j:Nat):Int).toNat=
      Flag.wall ([] : Tally.Program α) []+j by omega]
  exact (congrFun q j).trans (congrFun (Motion.Input.tail r [] [] w) j).symm

theorem west (k : Nat) :
    h.board r v w (-↑(h.left v w+k:Nat))=Motion.Input.wallpaper k := by
  rw [left,Nat.add_assoc,aligned,←Nat.add_assoc]
  exact Motion.Input.westSide _ _ _ _ _

theorem literal (j : Nat) :
    h.board r v w (-↑((finish h.point v).wall+(5850*j+1323):Nat))=
      Positive.load r (Motion.Input.slot w j).2 := by
  rw [h.aligned]
  exact Motion.Input.input r [] [] w j

theorem project (z : Int) : ∃p : Pin α,∀d,h.board d v w z=Positive.load d p := by
  by_cases e : 0<z
  · exact ⟨.z,fun d => h.east d v w _ e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases l : i<h.point.wall
  · obtain ⟨p,q⟩ := h.wire i l
    exact ⟨p,fun d => (h.negative d v w i).trans (q d _)⟩
  by_cases k : i<(finish h.point v).wall
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    obtain ⟨p,q⟩ := (all h.point v).wire j (by omega)
    exact ⟨p,fun d => (h.negative d v w _).trans ((congrFun (h.tail d _) j).trans (q d _))⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
  obtain ⟨p,q⟩ := Motion.Input.wire [] [] w (-↑(Flag.wall ([] : Tally.Program α) []+j:Nat))
  exact ⟨p,fun d => (h.aligned d v w j).trans (q d)⟩

theorem projection :
    ∃p : Int → Pin α,∀d z,h.board d v w z=Positive.load d (p z) :=
  ⟨fun z => Classical.choose (h.project v w z),
    fun d z => Classical.choose_spec (h.project v w z) d⟩

end Reader

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
