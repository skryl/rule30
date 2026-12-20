import Rule30.LampStopBankSiftCheck

/-!
Read the surviving marker or follow a diagnostic edit through
the rest of the middle plate. The western continuation is the
same one the unedited flight would encounter.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Sift
open HiddenFollow.Phase (cleared)
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Ruler (frame)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x w : Row} {j : Int} {b d : Bool}

def changed (x : Row) (j : Int) := Edit.flip (run x 118) (j+15)

theorem read (a : Edge x j .b (index b))
    (u : Strip x (j-1194) 1194 (plate (part d))) :
    Strip (run x 118) (j-1076) (width d b) (pivot d b) := by
  let n := Lane.b.offset (index b)
  let s := Lane.b.state (index b)
  have l : n≤118 := (by decide : ∀i,Lane.b.offset i≤118) (index b)
  have v := verified (part d) (index b)
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
  have src : (part d).src=.b := by cases d <;> rfl
  have w := (layers v.1.1 (by rw [src];exact a.1) u).1
  rw [src] at w
  have f : Has (view (frame x n) (j-1194)) 0 1194
      (layer (part d) (plate (part d)) n) := by
    intro k h
    rw [view,Int.zero_add]
    exact (w k h).symm
  have g : Has (view (frame x n) (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
    intro k h
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (a.2.1 k h).symm
  have c := seen d b
  simp only [before,Bool.and_eq_true] at c
  have p := c.1
  unfold seed at p
  rw [src] at p
  have z := ((TagRelay.Sixteen.Ending.begin (f.append g)).advance p).1
  rw [HiddenFollow.Phase.Tap.plane,←Ruler.add,show n+(118-Lane.b.offset (index b))=118 by
    unfold n at *;omega] at z
  intro k h
  have e := z k h
  rw [view,frame,show j-1194+(0+↑k)+↑(118:Nat)=j-1076+↑k by omega] at e
  exact e.symm

theorem visible (h : Strip x (j-1076) (width d b) (pivot d b)) : x (j+15)=(d && b) := by
  have g := seen d b
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [show j+15=j-1076+↑(1091:Nat) by omega,h _ g.2.1,g.2.2]

theorem write (h : Strip x (j-1076) (width true b) (pivot true b)) :
    Strip (Edit.flip x (j+15)) (j-1076) (width true b) (edited b (pivot true b)) := by
  rw [Edit.flip,visible h,Bool.true_and,show j+15=j-1076+↑(1091:Nat) by omega]
  exact HiddenTile.Cascade.edit h _ _

theorem onward (h : Strip x j (width true b) (edited b (pivot true b))) :
    HiddenFollow.Phase.Bridge.Arrival x j 135 (Lane.c.state (index (!b))) (elapsed b) := by
  have f : Has (view x j) 0 (width true b) (edited b (pivot true b)) := by
    intro k h'
    rw [view,Int.zero_add]
    exact (h k h').symm
  have g := flipped b
  simp only [after,Bool.and_eq_true] at g
  obtain ⟨a,e⟩ := (TagRelay.Sixteen.Ending.begin f).advance g.2
  rw [HiddenFollow.Phase.Tap.plane] at a
  refine ⟨?_,?_,(by decide : ∀b,(135+elapsed b)%34=(Lane.c.state (index (!b))).phase%34) b⟩
  · intro k l
    refine ⟨evolve (edited b (pivot true b)) k,?_,cleared g.1 l⟩
    intro r u
    have w := e k l r u
    rw [HiddenFollow.Phase.Tap.plane] at w
    exact w
  intro r u
  have w := a r u
  rw [Int.zero_add] at w
  exact w.symm

theorem mark (a : Edge x j .b (index b))
    (h : ∀r,r<j → x r=placePart (part d) j w r) :
    run x 118 (j+15)=(d && b) := by
  apply visible
  apply read a
  intro r l
  rw [h _ (by omega),placePart,load,if_neg (by omega),
    show (j-1194+↑r-(j-1194)).toNat=r by omega]

theorem recover (a : Edge x j .b (index b))
    (h : ∀r,r<j → x r=placePart .carry j w r) :
    Edge (run (changed x j) 767) (j-309) .c (index (!b)) ∧
    ∀r,r<j-309 → run (changed x j) 767 r=w r := by
  have u : Strip x (j-1194) 1194 (plate .carry) := by
    intro r l
    rw [h _ (by omega),placePart,load,if_neg (by omega),
      show (j-1194+↑r-(j-1194)).toNat=r by omega]
  have s := read (d:=true) a u
  have z := onward (write s)
  have c := move (k:=18) (t:=767) (r:=Lane.c.offset (index (!b))) z (by decide)
  rw [show j-1076+↑(767:Nat)=j-309 by omega] at c
  refine ⟨c,?_⟩
  have old := traverse (a:=.carry) a u (verified _ _)
  rw [show Part.carry.cost+Part.carry.dst.offset (Part.carry.send (index b))=
      118+(767+Lane.c.offset (Part.carry.send (index b))) by
      simp only [Part.cost,Part.dst];omega] at old
  have e := move (k:=135) old (by decide)
  rw [show j-1194+↑(118:Nat)=j-1076 by omega] at e
  have g : ∀r,r<j-1076 → changed x j r=run x 118 r := by
    intro r l
    rw [changed,Edit.flip,HiddenTile.Cascade.set,if_neg (by omega)]
  have k := Edit.intact (t:=767) g (p:=135) (fun n l => z.1 n (by unfold elapsed;omega))
    (fun n l => e.1 n (by omega))
  intro r l
  rw [k _ (by omega),←run_add]
  exact (pass (a:=.carry) a h).2 r (by simp only [Part.port,Part.cost];omega)

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Sift
