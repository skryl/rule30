import Rule30.ForwardLoomBarrierReport

/-! Early crossings also survive arbitrary variation outside the
same fixed half-line. There is no early lock assumption. -/
namespace Rule30.ForwardLoom.Barrier
open HiddenTile Weave Weave.Block
open Scale (detector pin stop)
open Ruler (frame)

variable {X : Nat → Row} {B j : Int} {s : Bool} {bs : List Block}
    {a t : Nat} {w : Script} {k : Nat}

theorem Stage.cross {us : List Block} (v : Stage X B a j s (us++bs)) (h : Safe X B) :
    Stage X B (a+time us s) (j-↑(width us)) (state us s) bs := by
  induction us generalizing a j s with
  | nil => simpa only [time,width,state,Nat.add_zero,Int.natCast_zero,Int.sub_zero] using v
  | cons b us ih =>
    rw [List.cons_append] at v
    have g := ih (v.next h)
    rw [time,width,state,←Nat.add_assoc,
      show j-↑(span b+width us:Nat)=j-↑(span b)-↑(width us) by omega]
    exact g

theorem crossing (h : Hot (moving X t) (-↑t) false (weigh::bs)) : detector.fires (X t) := by
  apply (Scale.fires (X t) 0).mpr
  rw [Ruler.origin,Int.natCast_zero,Int.sub_zero]
  intro i hi
  by_cases e : i=64
  · have z := (h.2 0 (by decide)).trans (live false).1
    rw [moving,Int.natCast_zero,Int.add_zero,show -(↑t:Int)+↑t=0 by omega] at z
    rw [e,Scale.top.2,show (-64:Int)+↑(64:Nat)=0 by decide,z]
  have a := h.1
  rw [Cold] at a
  have z := a.1 (1337+i) (by change 1337+i<1401;omega)
  rw [moving,show span weigh=1401 from rfl,
    show -↑t-↑(1401:Nat)+↑(1337+i:Nat)+↑t= -64+↑i by omega] at z
  rw [z,Scale.top.1,Nat.testBit_shiftRight]
  rfl

theorem Safe.early (h : Safe X B) (q : Balance.Setup (X 0) w k)
    (e : X 0 (pin w)=s) (l : pin w+591≤B) (f : score w s<k) :
    detector.fires (X (Scale.whenHit w s)) := by
  let r := 3*k-(Scale.count w s+1)
  have split : Scale.wire w k=Scale.line w (Scale.count w s)++(weigh::Scale.track r) := by
    rw [Scale.wire,Scale.line,Scale.line,List.append_assoc,Scale.track,Scale.track,
      Scale.track,←List.replicate_succ,
      show List.replicate (Scale.count w s) weigh++List.replicate (r+1) weigh=
        List.replicate (Scale.count w s+(r+1)) weigh by simp,
      show Scale.count w s+(r+1)=3*k by unfold r Scale.count;omega]
  have g := q.1
  rw [split] at g
  have z := ((h.first g e (by unfold pin at l;omega)).cross h).live
  rw [←duration,Scale.position,(Scale.timing w (Scale.count w s) s).1] at z
  exact crossing z

theorem Safe.outcome (h : Safe X B) (q : Balance.Setup (X 0) w k)
    (e : X 0 (pin w)=s) (l : pin w+591≤B) :
    (∃t,detector.fires (X t)) ↔ score w s≠k := by
  by_cases f : k≤score w s
  · have g : Locked X B w k s := ⟨h,q,e,f,l⟩
    simp only [g.report]
    constructor
    · rintro ⟨_,_,a⟩;omega
    intro a
    exact ⟨_,rfl,by omega⟩
  exact iff_of_true ⟨_,h.early q e l (by omega)⟩ (by omega)

end Rule30.ForwardLoom.Barrier
