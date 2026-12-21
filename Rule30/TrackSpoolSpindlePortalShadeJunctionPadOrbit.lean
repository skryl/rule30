import Rule30.TrackSpoolSpindlePortalShadeJunctionPadList

/-!
At an arbitrary program position, read an input block directly on
the finite initial row. The remaining frame is independent of every
data bit. The three-way result and its reuse are also actual cells
in the same clipped orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
namespace Pad
variable {t r m : Nat} {v : List Op} {w : List Bool}
open Binary.Field (script late)
variable {f : Query}
variable {p q : Code}

def task (p : Code) (w : List Bool) (f : Query) (q : Code) := p++(w,f)::q

theorem ends (p q : Code) (n t : Nat) :
    endRay n t (p++q)=endRay (endRay n t p) (clock t p) q := by
  induction p generalizing n t with
  | nil => rfl
  | cons b p ih =>
    rcases b with ⟨w,f⟩
    rw [List.cons_append,endRay,endRay,clock,ih]

theorem readyAt (p q : Code) (w : List Bool) (f : Query) :
    Ready (tape (task p w f q)) (date p) (size p) (eval 0 p)
      (stage (date p) w f (compile (endAt (date p) w.length) q (fun _=>false))) := by
  have h := init (task p w f q)
  rw [task,join,compile] at h
  exact execute h

theorem space (p q : Code) (w : List Bool) (f : Query) :
    address (size p) (date p) w.length≤size (task p w f q) := by
  rw [size,task,size,ends,endRay]
  exact (increase _ _ _).1

theorem record (j : Nat) (h : j<w.length) (e : k<713) :
    row (task p w f q) (-↑(size p+713*j+k:Nat))=tile (date p) w[j] k := by
  have part (u : List Bool) (v : Tape) (a b : Nat) (l : b<u.length) :
      tiles a u v (713*b+k)=tile a u[b] k := by
    induction u generalizing b with
    | nil => simp at l
    | cons z u ih =>
      cases b with
      | zero => rw [Nat.mul_zero,Nat.zero_add,tiles,Rec.concat,if_pos e];rfl
      | succ b =>
        rw [tiles,Rec.concat,if_neg (by omega),Nat.mul_succ,
          show 713*b+713+k-713=713*b+k by omega,List.getElem_cons_succ]
        exact ih _ _
  have l := space p q w f
  unfold address port at l
  rw [row,Cadence.tape,if_pos (by omega),Nat.add_assoc]
  have s := congrFun (wire (readyAt p q w f)) (713*j+k)
  exact s.trans (part ..)

theorem fixed (p q : Code) (w : List Bool) (f : Query) (j : Nat)
    (l : j<1064+span (boundary (date p) w.length)) :
    row (task p w f q) (-↑(port (size p) w.length+j:Nat))=
      bundle (date p) w.length f (fun _=>false) j := by
  have e := space p q w f
  unfold address at e
  rw [row,Cadence.tape,if_pos (by omega)]
  exact sealed (readyAt p q w f) _ l

theorem showStep (p q : Code) (w : List Bool) (f : Query) :
    let j := entered (date p) w.length
    let u := port (size p) w.length
    let y := cell (task p w f q)
    let z := three (total (eval 0 p) w)
    Growth.triple (y (j+97) (u+126)) (y (j+97) (u+127))=z ∧
    y (j+103) (u+136)=bit (choose f) z ∧ y (j+603) (u+869)=(!f z) ∧
    y (endAt (date p) w.length) (address (size p) (date p) w.length-1)=f z := by
  have h := readyAt p q w f
  obtain ⟨a,b,c⟩ := internal h
  have g := reported (cycle h)
  have l := space p q w f
  unfold address at l
  dsimp only
  rw [raw _ _ _ (by omega),raw _ _ _ (by omega),raw _ _ _ (by omega),
    raw _ _ _ (by omega),raw _ _ _ (by unfold address;omega)]
  rw [show port (size p) w.length+128=port (size p) w.length+126+2 by omega,Growth.decode] at a
  exact ⟨a,b,c,g.trans ((by decide : ∀x : Bool,decide (x.toNat≠0)=x) _)⟩

end Pad
end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
