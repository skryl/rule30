import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoClampTape

/-!
One-site intervention at the report. For every input of at least two units the ordinary high gate keeps the full count. Replacing it with low leaves exactly one unit. Both branches feed exactly the same arbitrary continuation.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp
open Three (western)
open Ruler (frame)
open Twin.Stage

variable {x : Row} {w i : Nat} {s : Tape} {c : Bool}

theorem gate (l : 0<i) (h : Train x w i c) :
    Shows x w lead ∧ Shows (frame x 4) w (digits "12201") := by
  obtain ⟨r,g⟩ := Nat.exists_eq_add_of_le l
  rw [Train,g,Nat.add_comm 1 r,stack,append_train,List.reverse_append,List.append_assoc] at h
  have q := Meet.take h
  rw [show (Twin.train history [] 1).reverse=lead++(digits "12201"++digits "220") by rfl] at q
  exact ⟨Meet.take q,Meet.take (Meet.skip q)⟩

theorem lower (e : 2≤w) (l : 0<i) (h : Train x w i c) (d : drop (western x) w=load s) :
    let y := force (frame x 4) (w-2) false
    Reset.Stored (frame y 188) (w+354) 4 ∧ drop (western (frame y 188)) (w+354)=s := by
  obtain ⟨p,r⟩ := gate l h
  let y := force (frame x 4) (w-2) false
  let n := 600
  have v := view x n
  have q := view y n
  have a := (v.history e (u:=lead) (by decide : 0+2*lead.length≤600)).mpr p
  have b := (q.history e (u:=stopped) (by decide : 0+2*stopped.length≤600)).mpr (dropGate e r)
  have z : drop (crop y n) (n+w)=drop (steps (crop x n) 4) (n+w) := by
    rw [q.tail (by omega),(v.advance 4).tail (by unfold n;omega)]
    funext j
    rw [drop,western,drop,western]
    exact if_neg (by omega)
  obtain ⟨u,m⟩ := changed (by omega) a ((v.tail (w:=w) (by omega)).trans d) b z
  rw [Nat.add_assoc] at u m
  refine ⟨((q.advance 188).history (by omega) ?_).mp u,?_⟩
  · rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
    unfold n;omega
  exact ((q.advance 188).tail (by unfold n;omega)).symm.trans m

theorem trial (e : 2≤w) (l : 2≤i) (h : Reset.Stored x w (4*i))
    (d : drop (western x) w=Keep.load s) :
    let y := force (frame x 220) (w+276) false
    Reset.Stored (frame y 188) (w+632) 4 ∧ drop (western (frame y 188)) (w+632)=s := by
  obtain ⟨a,g⟩ := emit e h (d.trans (Keep.roll s))
  rw [suffix,if_neg (by omega),Reset.setup,shiftStock,show 20=16+4 by rfl,release] at g
  have q := lower (by omega) (by omega) a g
  rw [←Ruler.add,show w+278-2=w+276 by omega,show w+278+354=w+632 by omega] at q
  exact q

theorem causal (e : 2≤w) (l : 2≤i) (h : Reset.Stored x w (4*i))
    (d : drop (western x) w=Keep.load s) :
    let y := force (frame x 220) (w+276) false
    frame x 220 (-↑(w+276:Nat))=true ∧
    Reset.Stored (frame x 408) (w+632) (4*i) ∧ drop (western (frame x 408)) (w+632)=s ∧
    Reset.Stored (frame y 188) (w+632) 4 ∧ drop (western (frame y 188)) (w+632)=s := by
  obtain ⟨a,p,g⟩ := Keep.read e h d
  rw [decide_eq_true (by omega : 0<i),show (2-↑(w+278:Nat):Int)= -↑(w+276:Nat) by omega] at a
  exact ⟨a,p,g,trial e l h d⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp

end Rule30.Grid.Revisit.Visit
