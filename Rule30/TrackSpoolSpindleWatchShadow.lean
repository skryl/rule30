import Rule30.TrackSpoolSpindleWatchCause
import Rule30.TrackSpoolSpindleThreadShadow

/-!
A blank eastern operand gives a reference boundary for compiling a
recurrent program. Its agreement on the west with the active circuit
lasts exactly as long as needed, for every incoming operand.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Ruler (frame)
open Thread (boot data cut hold Register)
open HiddenTile (Strip)
set_option maxRecDepth 6000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 600

variable {x y : Row} {j : Int} {a b d : Bool} {k : Nat} {c : Stage}

theorem Ready.agree (g : Ready x j a b k) (h : Ready y j a d k)
    (l : ∀i,i<j-34 → x i=y i) :
    ∀i,i<j-34 → frame x (time (k+1)) i=frame y (time (k+1)) i := by
  have u (t : Nat) (z : t≤time (k+1)) : ∀i,i<j-34 → frame x t i=frame y t i := by
    induction t with
    | zero => rw [Ruler.origin,Ruler.origin];exact l
    | succ t ih =>
      have s (r : Int) (w : r<j-32) : frame x t r=frame y t r := by
        by_cases e : r<j-34
        · exact ih (by omega) _ e
        rw [show r=j-34+↑(r-(j-34)).toNat by omega,
          g.boundary t (by omega) _ (by omega),h.boundary t (by omega) _ (by omega)]
      intro i w
      rw [HiddenTile.advance,HiddenTile.advance,s _ (by omega),s _ (by omega),s _ (by omega)]
  exact u _ (Nat.le_refl _)

def Program (x : Row) (j : Int) (c : Stage) :=
  Stock x j (c.pack (fun _ => false)) c.width

theorem Program.mount (s : Program x j c) (z : X x j b) : Mounted x j b c :=
  (Watch.mount (m:=0) (v:=fun _ => false) (c:=c) z s).1

theorem Program.shadow (s : Program x j c) (l : ∀r,j≤r → x r=false) :
    Ready x (c.port j) c.resident (c.signal true) c.cycles := by
  let y : Row := fun r => if r<j then x r else (letter false).testBit (r-j).toNat
  have u : Program y j c := by
    intro i h
    rw [show y (j-1-↑i)=_ from if_pos (by omega)]
    exact s i h
  have m : Mounted y j false c := u.mount (by
    intro i h
    rw [show y (j+↑i)=_ from if_neg (by omega),show (j+↑i-j).toNat=i by omega])
  have first : Strip x (c.port j-34) 34 (load c.resident) := by
    intro i h
    have z := m.start i h
    rwa [show y (c.port j-34+↑i)=_ from if_pos (by unfold Stage.port cut;omega)] at z
  have enter : Packet.Has x (j-549) 580 Thread.head := by
    intro i h
    by_cases z : i<549
    · have p := m.sender.gate.1 i z
      rwa [show y (j-549+↑i)=_ from if_pos (by omega)] at p
    rw [l _ (by omega)]
    have f := congrArg (fun v : Nat => v.testBit i)
      (Nat.mod_eq_of_lt (by decide : Thread.head<2^549))
    dsimp only at f
    rw [Nat.testBit_mod_two_pow,decide_eq_false z,Bool.false_and] at f
    exact f.symm
  have ready : Packet.Has (frame x 60) (j-549) 460 (Thread.target true) := by
    intro i h
    rw [frame,show j-549+↑i+↑(60:Nat)=j-549+↑(60:Nat)+↑i by omega]
    exact (enter.after (m:=460) 60 (by decide)).replace (Nat.le_refl _) Thread.blank i h
  have e : boot (frame x 60) (j-549) true :=
    Packet.Has.split (n:=456) (m:=4) (a:=Forward.packet Thread.flip)
      (b:=Forward.state (!true)) ready
  have f : ∀r,r<j-549 → frame x 60 r=frame y 60 r := by
    intro r d
    apply light_cone
    intro i _ b
    exact (if_pos (show i<j by omega)).symm
  have slot : Thread.Slot x (c.port j) hold := by
    have a := m.sender.chain c.size (by omega)
    rw [data,if_neg (by omega)] at a
    intro i h
    have z := a i h
    change i<456 at h
    rwa [show y (cut (j-549) (c.size+1)+↑i)=_ from if_pos (by unfold cut;omega)] at z
  obtain ⟨_,p,r⟩ := m.sender.go e f
  refine ⟨first,?_,?_⟩
  · rw [←Stage.sync];exact slot.early.join (by decide) p
  rw [←Stage.sync,span,Ruler.add]
  exact r

end Rule30.TrackSpool.Spindle.Watch
