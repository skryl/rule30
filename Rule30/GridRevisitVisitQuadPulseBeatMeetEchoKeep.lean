import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoOrbit

/-!
Nondestructive zero read. The unchanged 632-ray plate restores the original count after 408 ticks. At tick 220 it has already emitted the explicit zero test, even at zero. The untouched continuation is arbitrary.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Keep
open Three (western)
open Ruler (frame)
open Twin.Stage

def load (s : Tape) := prefixTape route (reserve 14 (Reset.setup s))

variable {s x : Tape} {n i : Nat}

private theorem unpack (s : Tape) : reserve 18 (fillTrace (stack 4) s)=reserve 14 s := by
  have join (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons p u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
  rw [reserve,reserve,stack,stack,stack,show 18=4+14 by rfl,
      append_train,join,Repeat.unpacked]

theorem roll (s : Tape) : load s=delay (fillTrace (stack 4) (Reset.setup s)) := by
  rw [load,delay,unpack]

theorem loaded : stock=load stock := by
  rw [roll,Reset.setup,fixed stable,stack,Field.cycle (prepend _ stable)]
  exact panel.trans (by rw [afterTest,Reset.setup,fixed stable])

theorem expose (hn : 2≤n) (h : Future x n ((stack i).reverse++fence)) (d : drop x n=load s) :
    Running (steps x 168) (n+278) i true ∧ drop (steps x 168) (n+278)=Reset.setup s := by
  obtain ⟨p,z⟩ := issue hn h (d.trans (roll s))
  have a : Running x (n+278) (14+i) true := by
    refine ⟨p,⟨?_⟩⟩
    rw [show pair=Field.register true++pair.drop 12 by rfl] at z
    apply gathered
    intro t l
    have e := sample z (t:=t) (by simp;omega)
    rw [List.getElem_append_left l] at e
    exact e
  have g : drop x (n+278)=reserve 14 (Reset.setup s) :=
    Field.endStock (w:=route) d
  have k : trace (steps x 168) (n+278) 168=stack 14 := p.split.1
  exact ⟨a.delay,by rw [Repeat.before,k,g,reserve,Repeat.packed]⟩

theorem recover (hn : 2≤n) (h : Future x n ((stack i).reverse++fence)) (d : drop x n=load s) :
    Future (steps x 408) (n+632) ((stack i).reverse++fence) ∧
    drop (steps x 408) (n+632)=s := by
  obtain ⟨p,u⟩ := expose hn h d
  rw [show 408=168+240 by rfl,steps_add,show n+632=n+278+354 by omega]
  exact Reset.convert (by omega) p u

theorem read {y : Row} {w : Nat} (e : 2≤w) (h : Reset.Stored y w (4*i))
    (d : drop (western y) w=load s) :
    frame y 220 (2-↑(w+278:Nat))=decide (0<i) ∧
    Reset.Stored (frame y 408) (w+632) (4*i) ∧ drop (western (frame y 408)) (w+632)=s := by
  have b := report (emit e h (d.trans (roll s)))
  rw [←Ruler.add] at b
  let n := 1000+96*i
  have v := view y n
  have f := (v.history e (u:=(stack (4*i)).reverse++fence)
    (by rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
        unfold n;omega)).mpr h
  obtain ⟨u,a⟩ := recover (by omega) f ((v.tail (w:=w) (by omega)).trans d)
  rw [Nat.add_assoc] at u a
  refine ⟨b,((v.advance 408).history (by omega) ?_).mp u,?_⟩
  · rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
    unfold n;omega
  exact ((v.advance 408).tail (by unfold n;omega)).symm.trans a

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Keep

end Rule30.Grid.Revisit.Visit
