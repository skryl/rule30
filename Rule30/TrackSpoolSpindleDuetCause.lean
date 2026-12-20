import Rule30.TrackSpoolSpindleDuet

/-!
The east operand is read from a single generated site at age three.
Changing just that site is sufficient to realize the other east
operand downstream, with the remaining program unchanged.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile (Strip)
open StripPlan (Part)
open Ruler (frame)
set_option maxHeartbeats 8500000
set_option Elab.async false

def edit (x : Row) (j : Int) (d : Bool) := HiddenTile.Cascade.set (frame x 3) (j+8) d

theorem probe : ∀a b d : Bool,∀u : Fin 4,
    let s := Quotient.Delay.Select.advance (2^12*(2^16*u.val+pair a b)+p.code) 3
    s.testBit 20=b ∧
      (Quotient.Delay.Select.advance (HiddenTile.Cascade.change s 20 d) 6)%4096=mid a d := by
  decide +kernel

variable {x : Row} {j : Int} {a b : Bool} {ps : List Part}

theorem Two.probe (h : Two x j a b) (s : StripPlan.Ready x j (p::ps)) (d : Bool) :
    frame x 3 (j+8)=b ∧ Strip (frame (edit x j d) 6) (j-12) 12 (mid a d) ∧
    StripPlan.Ready (frame (edit x j d) 6) (j-12) ps := by
  obtain ⟨u,v⟩ := Burst.room h (check a b).1 2
  have z := Quotient.Delay.Select.steps (HiddenTile.Pace.join s.first v p.bound) 3
  have m := HiddenTile.Cascade.edit z 20 d
  have l := z 20 (by decide)
  rw [show j-↑p.width+↑(20:Nat)=j+8 by change j-12+20=j+8;omega] at m l
  obtain ⟨e,f⟩ := Duet.probe a b d u
  refine ⟨l.trans e,(Quotient.Delay.Select.steps m 6).trim (Nat.le_refl _) f,?_⟩
  intro i r
  rw [edit,distant _ _ (by omega),←Ruler.add]
  exact (h.first s).2 i r

theorem Two.alternate (h : Two x j a b) (s : StripPlan.Ready x j (gate++ps)) (d : Bool) :
    frame x 3 (j+8)=b ∧ edit x j d (j+8)=d ∧
    (∀i,i≠j+8 → edit x j d i=frame x 3 i) ∧
    X (frame (edit x j d) 12) (j-20) (nand a d) ∧
    StripPlan.Ready (frame (edit x j d) 12) (j-20) ps := by
  obtain ⟨l,m,t⟩ := h.probe s d
  have f := second m t
  rw [←Ruler.add,show j-12-8=j-20 by omega] at f
  exact ⟨l,by rw [edit,HiddenTile.Cascade.set,if_pos rfl],
    fun i g => by rw [edit,HiddenTile.Cascade.set,if_neg g],f⟩

end Rule30.TrackSpool.Spindle.Duet
