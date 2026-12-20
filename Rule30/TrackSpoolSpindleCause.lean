import Rule30.TrackSpoolSpindleRun

/-!
One generated control cell suffices for either intervention.
At age one, changing the raw X signal changes the full Y write.
At age seven, changing the a cell inside the generated Y record
changes the following literal X letter. Each single-site change
reaches every subsequent cycle.
-/
namespace Rule30.TrackSpool.Spindle
open HiddenTile (Strip)
open HiddenTile.Cascade (set change edit)
open Ruler (frame)
set_option maxHeartbeats 5000000

def First (x : Row) (j : Int) (b : Bool) := set (frame x 1) (j+4) b
def Second (x : Row) (j : Int) (b : Bool) := set (frame x 7) (j-6) b

theorem changed : ∀a b : Bool,
    (Quotient.Delay.Select.advance
      (change (2^10*record a+read) 18 b) 7)%256=letter b ∧
    ∀p : Fin 16,
      let w := 2^14*(2^8*p.val+letter a)+write
      (Quotient.Delay.Select.advance w 1).testBit 18=a ∧
      (Quotient.Delay.Select.advance
        (change (Quotient.Delay.Select.advance w 1) 18 b) 6)%4096=record b := by
  decide +kernel

variable {x y : Row} {j k : Int} {a : Bool} {t : Nat}

theorem switchX (h : X x j a) (s : Strip x (j-14) 14 write) (b : Bool) :
    frame x 1 (j+4)=a ∧ Y (frame (First x j b) 6) (j-14) b := by
  obtain ⟨v,l,u⟩ := HiddenTile.Restart.packed x (j+8) 4
  have g : Strip x (j+8-↑(8:Nat)) 8 (letter a) := by
    rw [show j+8-↑(8:Nat)=j by omega];exact h
  have d := HiddenTile.Pace.join g u (by cases a <;> decide)
  rw [show j+8-↑(8:Nat)=j by omega] at d
  have p := Quotient.Delay.Select.steps (HiddenTile.Pace.join (l:=14) s d (by decide)) 1
  have f := edit p 18 b
  have z := p 18 (by decide)
  rw [show j-↑(14:Nat)+↑(18:Nat)=j+4 by omega] at f z
  obtain ⟨m,q⟩ := (changed a b).2 ⟨v,l⟩
  exact ⟨z.trans m,(Quotient.Delay.Select.steps f 6).trim (by decide) q⟩

theorem switchY (h : Y x j a) (s : Strip x (j-10) 10 read) (b : Bool) :
    x (j+8)=a ∧ X (frame (set x (j+8) b) 7) (j-10) b := by
  have p := HiddenTile.Pace.join (l:=10) s h (by decide)
  have f := edit p 18 b
  rw [show j-↑(10:Nat)+↑(18:Nat)=j+8 by omega] at f
  exact ⟨(h 8 (by decide)).trans (by cases a <;> decide),
    (Quotient.Delay.Select.steps f 7).trim (by decide) (changed a b).1⟩

theorem distant (x : Row) (i : Int) (l : i+2*↑t<k) (b : Bool) :
    frame (set x k b) t i=frame x t i := by
  apply light_cone
  intro m _ u
  rw [HiddenTile.Cascade.set,if_neg (by omega)]

theorem untouched (g : Ready (frame x t) j) (l : j+2*↑t≤k) (b : Bool) :
    Ready (frame (set x k b) t) j := by
  intro n
  rw [distant _ _ (by omega),g]

theorem Ready.write (s : Ready x j) : Strip x (j-14) 14 Spindle.write := by
  intro i l
  rw [show j-14+↑i=j-24+↑(10+i) by omega,s.first _ (by omega)]
  exact (by decide : ∀k : Fin 14,stock.testBit (10+k.val)=Spindle.write.testBit k.val) ⟨i,l⟩

theorem Ready.read (s : Ready x j) : Strip (frame x 7) (j-14-10) 10 Spindle.read := by
  rw [show j-14-10=j-24 by omega]
  exact (Quotient.Delay.Select.steps s.first 7).trim (by decide) table.2.2

theorem Live.first (h : Live x j a) (b : Bool) :
    let z := First x j b
    frame x 1 (j+4)=a ∧ z (j+4)=b ∧ (∀i,i≠j+4 → z i=frame x 1 i) ∧
    Y (frame z 6) (j-14) b ∧ Live (frame z 13) (j-24) b := by
  obtain ⟨u,v⟩ := switchX h.2 h.1.write b
  have w : Strip (frame (First x j b) 6) (j-14-10) 10 read := by
    intro i l
    rw [First,distant _ _ (by omega),←Ruler.add]
    exact h.1.read i l
  have g := h.step.2.1
  rw [show 14=1+13 by rfl,Ruler.add] at g
  have k := v.send w
  rw [←Ruler.add,show j-14-10=j-24 by omega] at k
  exact ⟨u,by rw [First,HiddenTile.Cascade.set,if_pos rfl],fun i l => by rw [First,HiddenTile.Cascade.set,if_neg l],v,
    untouched g (by omega) b,k⟩

theorem Live.second (h : Live x j a) (b : Bool) :
    let z := Second x j b
    frame x 7 (j-6)=a ∧ z (j-6)=b ∧ (∀i,i≠j-6 → z i=frame x 7 i) ∧
    Live (frame z 7) (j-24) b := by
  obtain ⟨u,v⟩ := switchY h.step.1 h.1.read b
  rw [show j-14+8=j-6 by omega] at u v
  rw [show j-14-10=j-24 by omega] at v
  have g := h.step.2.1
  rw [show 14=7+7 by rfl,Ruler.add] at g
  exact ⟨u,by rw [Second,HiddenTile.Cascade.set,if_pos rfl],fun i l => by rw [Second,HiddenTile.Cascade.set,if_neg l],
    untouched g (by omega) b,v⟩

end Rule30.TrackSpool.Spindle
