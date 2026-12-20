import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkRow
import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoStock

/-!
The entire assignment uses one common western period and one common eastern period. Both exteriors are fixed before any branch is taken.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Three (western)
open Twin.Stage
open Field.Pair.Trio

private theorem materialStable (w : List Bool) {s : Tape} (a : Stable s) :
    reserve 14 (Words.material w s)=Words.material w s := by
  have k := Repeat.unpacked (stack 14) (Words.material w s)
  rw [(Words.panel w 0).shift,stack,Field.cycle a] at k
  exact k

private theorem beyond (w : List Bool) (s : Tape) :
    drop (prefixTape w s) (Field.width w)=s := by
  funext i;exact Field.late _ _ _

theorem Op.endStock (o : Op) : drop (o.slot stock) o.rays=stock := by
  rw [Op.slot,Op.rays,Rec.split,Rec.split,load,show 262=20+(14+Field.width tail) by rfl,
    Rec.split,Rec.tail,Rec.split,Rec.tail,more,beyond,Op.rewards,Words.choose,Words.setup,
    Reset.setup,fixed stable,fixed (prepend _ stable),materialStable _ (prepend _ stable),
    Words.rays,show 6+8*(o.write+o.add)=(Words.word 0 o.write o.add false).length by rw [Words.length,Nat.zero_add],
    (Words.panel _ 0).tail,show 354=Field.width Reset.route by rfl,beyond]

theorem west (h : Nat) (o : Op) (i : Nat) :
    input h o stock (-↑(36+o.rays+i:Nat))=stock i := by
  have d := (Loop.ready h (o.slot stock)).payload
  have z : drop (western (input h o stock)) (36+o.rays)=stock := by
    rw [Rec.split,input,d,o.endStock]
  exact congrFun z i

theorem east (h : Nat) (o : Op) (s : Tape) (p : Int) (l : ↑(Loop.shift h)<p) :
    input h o s p=Three.wind 4 p := Loop.east h _ p l

private theorem sameWord (u v a b : Bool) :
    ∀i : Fin 20, i.val≠6 → i.val≠8 →
      (word u v).testBit i.val=(word a b).testBit i.val := by
  cases u <;> cases v <;> cases a <;> cases b <;> decide +kernel

theorem independent (h : Nat) (s : Tape) (u v a b : Bool) (w r : Nat)
    {p : Int} (l : p≠ -42) (k : p≠ -44) :
    input h ⟨u,v,w,r⟩ s p=input h ⟨a,b,w,r⟩ s p := by
  unfold input Loop.install Loop.origin board
  split
  · rfl
  rw [Rec.concat,Rec.concat]
  split
  · rfl
  rw [show (-(p - ↑(Loop.shift h))).toNat - (Loop.shift h + 36)=(-p-36).toNat by omega]
  rw [Op.slot,Op.slot,load,load,Rec.concat]
  conv => rhs; rw [Rec.concat]
  split
  · exact sameWord u v a b ⟨(-p-36).toNat,by omega⟩ (by show (-p-36).toNat≠6; omega) (by show (-p-36).toNat≠8; omega)
  rfl

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
