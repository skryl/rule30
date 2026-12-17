import Rule30.TrackLyricWestProbeRollCM
import Rule30.DoubleRelayBobbinCodeRun

/-! The first generation writes one distinct twelve-bit record for
each letter, regardless of its value. Two equal-length initial tapes
that split after a common prefix have the same end address at the
first difference in those generated records. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1600

def payload (b : Bool) : Word := [!b,b,false,false,false,false,false,false,false,false]
def child (b : Bool) : Word := false::false::payload b
def children (u : Word) := u.flatMap child
def front (u : Word) := children u++[false,false]
def rest (b : Bool) (v : Word) := payload b++children v
def moreBits (P u : Word) := Code.emit (p:=table P) ⟨0,(table P).positive⟩ (front u)

theorem count (w : Word) : (children w).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [children,List.flatMap_cons,List.length_append,←children,ih,List.length_cons]
    rw [show (child a).length=12 by rfl]
    omega

theorem generation (P w : Word) :
    iterateSource CTS.next (CTS.initial (table P) (Weave.input w)) (Weave.input w).length=
      (⟨⟨0,(table P).positive⟩,children w⟩ : CTS.Config (table P)) := by
  let c := (Track.machine P).compile
  have g : Weave.middle (w.flatMap (c.write false))=children w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,Weave.middle,List.flatMap_append,←Weave.middle,←Weave.middle,ih]
      cases a <;> rfl
  have b := Code.cycle (CTS.initial (table P) (Weave.input w))
  rw [show (CTS.initial (table P) (Weave.input w)).tape=Weave.input w by rfl,
    ←Track.Shape.start,Weave.first] at b
  change _=Weave.pivot c false (w.flatMap (c.write false)) at b
  rw [Weave.pivot,g] at b
  exact b

theorem split (u v : Word) (a : Bool) : children (u++a::v)=front u++rest a v := by
  rw [children,List.flatMap_append,List.flatMap_cons,front,List.append_assoc];rfl

theorem original (P w : Word) :
    line (table P) (Weave.input w) (Weave.input w).length=children w := by
  rw [line,generation]

theorem generated (P u v : Word) (a : Bool) :
    let w := Weave.input (u++a::v)
    line (table P) w (w.length+(front u).length)=rest a v++moreBits P u := by
  dsimp only
  rw [line,Code.plus,generation,split,Code.passBy]
  rfl

theorem gap (P u : Word) :
    8≤(moreBits P (false::u)).length := by
  let r := List.replicate 9 false++children u++[false,false]
  have a : front (false::u)=[false,false,true]++r := rfl
  rw [moreBits,a,Eight.emit.append,List.length_append]
  exact Nat.le_add_right 8 _

end Rule30.TrackLyric.West.Probe.Roll
