import Rule30.LampStopBankHighCheck

/-!
As in Wheel.Edit, the two certificates only establish a finite
flight. Here we recover the original unread western continuation
and the exact incoming state for the rest of the command.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Alternate
open HiddenFollow.Phase (cleared)
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Ruler (frame)
open Packet (Has evolve)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x w : Row} {j : Int} {b : Bool} {op : Op}

def changed (x : Row) (j : Int) := Edit.flip (run x 64) (j+1)

theorem read (a : Edge x j .a (start b)) (u : Strip x (j-1194) 1194 (plate .first)) :
    Strip (run x 64) (j-1130) (width b) (pivot b) := by
  let n := Lane.a.offset (start b)
  let s := Lane.a.state (start b)
  have l : n≤64 := (by decide : ∀i,Lane.a.offset i≤64) (start b)
  have v := verified .first (start b)
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
  have w := (layers v.1.1 a.1 u).1
  have f : Has (view (frame x n) (j-1194)) 0 1194 (layer .first (plate .first) n) := by
    intro k h
    rw [view,Int.zero_add]
    exact (w k h).symm
  have g : Has (view (frame x n) (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
    intro k h
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (a.2.1 k h).symm
  have d := seen b
  simp only [before,Bool.and_eq_true] at d
  have z := ((TagRelay.Sixteen.Ending.begin (f.append g)).advance d.1).1
  rw [HiddenFollow.Phase.Tap.plane,←Ruler.add,show n+(64-Lane.a.offset (start b))=64 by
    unfold n at *;omega] at z
  intro k h
  have e := z k h
  rw [view,frame,show j-1194+(0+↑k)+↑(64:Nat)=j-1130+↑k by omega] at e
  exact e.symm

theorem visible (h : Strip x (j-1130) (width b) (pivot b)) : x (j+1)=b := by
  have d := seen b
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at d
  rw [show j+1=j-1130+↑(1131:Nat) by omega,h _ d.2.1,d.2.2]

theorem write (h : Strip x (j-1130) (width b) (pivot b)) :
    Strip (Edit.flip x (j+1)) (j-1130) (width b) (edited b (pivot b)) := by
  rw [Edit.flip,visible h,show j+1=j-1130+↑(1131:Nat) by omega]
  exact HiddenTile.Cascade.edit h _ _

theorem onward (h : Strip x j (width b) (edited b (pivot b))) :
    HiddenFollow.Phase.Bridge.Arrival x j 107 (Lane.b.state (port b)) (elapsed b) := by
  have f : Has (view x j) 0 (width b) (edited b (pivot b)) := by
    intro k h'
    rw [view,Int.zero_add]
    exact (h k h').symm
  have g := flipped b
  simp only [after,Bool.and_eq_true] at g
  obtain ⟨a,d⟩ := (TagRelay.Sixteen.Ending.begin f).advance g.2
  rw [HiddenFollow.Phase.Tap.plane] at a
  refine ⟨?_,?_,(by decide : ∀b,(107+elapsed b)%34=(Lane.b.state (port b)).phase%34) b⟩
  · intro k l
    refine ⟨evolve (edited b (pivot b)) k,?_,cleared g.1 l⟩
    intro r u
    have w := d k l r u
    rw [HiddenFollow.Phase.Tap.plane] at w
    exact w
  intro r u
  have w := a r u
  rw [Int.zero_add] at w
  exact w.symm

theorem first (a : Edge x j .a (start b))
    (h : ∀r,r<j → x r=placePart .first j w r) :
    run x 64 (j+1)=b ∧ Edge (run (changed x j) 815) (j-315) .b (port b) ∧
    ∀r,r<j-315 → run (changed x j) 815 r=w r := by
  have u : Strip x (j-1194) 1194 (plate .first) := by
    intro r l
    rw [h _ (by omega),placePart,load,if_neg (by omega),
      show (j-1194+↑r-(j-1194)).toNat=r by omega]
  have s := read a u
  have z := onward (write s)
  have d := move (k:=4) (t:=815) (r:=Lane.b.offset (port b)) z (by decide)
  rw [show j-1130+↑(815:Nat)=j-315 by omega] at d
  refine ⟨visible s,d,?_⟩
  have old := traverse (a:=.first) a u (verified _ _)
  rw [show Part.first.cost+Part.first.dst.offset (Part.first.send (start b))=
      64+(815+Lane.b.offset (Part.first.send (start b))) by
      simp only [Part.cost,Part.dst];omega] at old
  have c := move (k:=107) old (by decide)
  rw [show j-1194+↑(64:Nat)=j-1130 by omega] at c
  have g : ∀r,r<j-1130 → changed x j r=run x 64 r := by
    intro r l
    rw [changed,Edit.flip,HiddenTile.Cascade.set,if_neg (by omega)]
  have k := Edit.intact (t:=815) g (p:=107) (fun n l => z.1 n (by unfold elapsed;omega))
    (fun n l => c.1 n (by omega))
  intro r l
  rw [k _ (by omega),←run_add]
  exact (pass (a:=.first) a h).2 r (by simp only [Part.port,Part.cost];omega)

theorem slot (a : Edge x j .a (start b)) (h : ∀r,r<j → x r=block op j w r) :
    run x 64 (j+1)=b ∧ Edge (run (changed x j) 2583) (j-935) .a (op.apply (start (!b))) ∧
    ∀r,r<j-935 → run (changed x j) 2583 r=w r := by
  unfold block at h
  obtain ⟨f,u,g⟩ := first a h
  obtain ⟨c,d⟩ := pass (a:=op.part) (by rw [op.src];exact u) g
  rw [op.dst] at c
  rw [op.port,op.cost,←run_add] at c d
  obtain ⟨e,z⟩ := pass (a:=.third) c d
  rw [show Part.third.port (j-624)=j-935 by simp only [Part.port,Part.cost];omega,
    ←run_add] at e z
  exact ⟨f,e,z⟩

theorem trigger {D t : Nat} {v : List Op} (q : 2647*(v.length+1)+6106+t=D)
    (h : Edge x (origin D (v.length+1)) .a (start b))
    (w : ∀r,r<origin D (v.length+1) → x r=west D (op::v) r) (s : Nat) :
    detector.fires (run (changed x (origin D (v.length+1))) s) ↔
    s+(t+64)=Dock.date D ∧ execute (op::v) (start (!b))=1 := by
  simp only [west,List.length_cons,tape] at w
  obtain ⟨_,a,d⟩ := slot h w
  rw [show origin D (v.length+1)-935=origin D v.length by unfold origin;omega] at a d
  exact Edit.resume (v:=v) (t:=2583) (k:=t+64) (by omega) a d s

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Alternate
