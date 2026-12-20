import Rule30.TrackSpoolSpindleAxleBankRun

/-!
Two ticks into the guard the inverse control bit is one physical
cell. Overwriting that single cell replaces the input of the next
command, with the entire data bank intact. Both directions work.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open Weighted (Op Q cells)
open HiddenTile (Strip)
open Quotient.Delay.Select (advance steps)
open Square (duration finish)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400

def inside (b : Bool) (v : Fin 16) :=
  advance (2^20*(2^16*v.val+Packet.trit.state (key b))+Weighted.code Weighted.pad) 2
def edit (x : Row) (j : Int) (d : Bool) := HiddenTile.Cascade.set x (j+4) (!d)
def body (w : List Entry) := (code w++exit).tail

theorem pivot : ∀b : Bool,∀v : Fin 16,(inside b v).testBit 24=(!b) ∧
    ∀d : Bool,advance (HiddenTile.Cascade.change (inside b v) 24 (!d)) 10%65536=
      Packet.trit.state (key d) := by
  decide +kernel

theorem head (w : List Entry) : code w++exit=Weighted.pad::body w := by
  cases w <;> rfl

variable {x : Row} {j : Int} {b : Bool} {w : List Entry}

theorem State.armed (h : State x j b w) :
    Weighted.Ready x j (key b) (Weighted.pad::body w) := by rw [←head];exact h

theorem State.corner (h : State x j b w) :
    ∃v : Fin 16,Strip (frame x 2) (j-20) 36 (inside b v) := by
  have seed : Strip x j 16 (Packet.trit.state (key b)) := fun i l => (h.reg i l).symm
  obtain ⟨v,u⟩ := Burst.room seed (by cases b <;> decide) 4
  have a : Strip x (j-20) 20 (Weighted.code Weighted.pad) :=
    fun i l => (h.armed.tape.1 i l).symm
  exact ⟨v,steps (HiddenTile.Pace.join a u (by decide)) 2⟩

theorem State.probe (h : State x j b w) : frame x 2 (j+4)=(!b) := by
  obtain ⟨v,a⟩ := h.corner
  rw [show j+4=j-20+↑(24:Nat) by omega,a _ (by decide)]
  exact (pivot b v).1

theorem State.replace (h : State x j b w) (d : Bool) :
    Weighted.Ready (frame (edit (frame x 2) j d) 10) (j-20) (key d) (body w) := by
  constructor
  · have z : Weighted.Ready (frame x 12) (j-20) (key b) (body w) :=
      consume [Weighted.pad] (v:=body w) h.armed
    have s := z.tape.shift (y:=frame (edit (frame x 2) j d) 10) 0 (by
      intro i l
      rw [Int.add_zero,show 12=2+10 by rfl,Ruler.add,frame,frame]
      apply light_cone
      intro k _ r
      exact if_neg (by omega))
    rwa [Int.add_zero] at s
  obtain ⟨v,a⟩ := h.corner
  have p := HiddenTile.Cascade.edit a 24 (!d)
  rw [show j-20+↑(24:Nat)=j+4 by omega] at p
  have g := (steps p 10).trim (Nat.le_refl _) ((pivot b v).2 d)
  exact fun i l => (g i l).symm

theorem bodyScore (w : List Entry) (b : Bool) :
    cells (body w)+20=width w.length+346 ∧
    duration (body w) (key b)+12=time w.length+endTime ∧
    finish (body w) (key b)=Ruler.pulse (!(eval w b)) := by
  have z := Square.append (code w) exit (key b)
  have a (v : Bool) : duration exit (key v)=endTime ∧
      finish exit (key v)=Ruler.pulse (!v) := by cases v <;> exact ⟨rfl,rfl⟩
  rw [head,cost,(execute w b).1,(execute w b).2,(a _).1,(a _).2,
    show cells exit=346 by rfl,duration,finish,cells] at z
  change _ ∧ 12+duration (body w) (key b)=_ ∧ 20+cells (body w)=_ at z
  exact ⟨(Nat.add_comm _ _).trans z.2.2,(Nat.add_comm _ _).trans z.2.1,z.1⟩

theorem State.trial (h : State x j b w) (d : Bool) :
    Ready (frame (edit (frame x 2) j d) (time w.length+endTime-2))
      (stop (line j w.length)) (!(eval w d)) := by
  have s := h.replace d
  have z := consume (body w) (v:=[]) (by rw [List.append_nil];exact s)
    (j:=j-20) (q:=key d) (x:=frame (edit (frame x 2) j d) 10)
  obtain ⟨a,b,c⟩ := bodyScore w d
  rw [←Ruler.add,c,show 10+duration (body w) (key d)=time w.length+endTime-2 by omega,
    show j-20-↑(cells (body w))=stop (line j w.length) by unfold stop line;omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Bank
