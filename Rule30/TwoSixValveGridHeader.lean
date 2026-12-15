import Rule30.TwoSixValveGridClock

/-!
The halt bit is already present at the end of the control block.
A single six-bit range of binary orders separates each block end
from all preceding and following instruction checkpoints.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table)
open Ray.Field (Board)
open Cursor (Machine Ready)
open Log (Entry address)

variable {m : Nat} (p : Table m) (c : Ray.State m)

def control (u : Machine m) :=
  send u.board (Ray.ROM.length m) u.layout.count (block u.table u.layout.command.1)

def wait (u : Machine m) := ((control u).width-u.board.width)/2

theorem header {u : Machine m} {z : Entry m} (h : Ready u p z) :
    let i := u.layout.count
    let o := Ray.ROM.length m
    control u=u.board.after (wait u) ∧
    (control u).read (alarm o i)=bit p u.layout.command.1 ∧
    9*2^(address o (i+(m+3))-6)≤wait u ∧
    wait u+Log.budget o i≤Log.budget o (i+(m+3)) := by
  obtain ⟨w,_,g⟩ := h.fit.active.ready.data.old
  have a := legal p u.layout.command.1
  have f := g.sent a
  obtain ⟨k,_,b,y⟩ := f.time
  have r := h.fit.count.trans g.limit
  have t : control u=Log.send u.board (Ray.ROM.length m) (block p u.layout.command.1) := by
    rw [control,h.table,r,send_eq g a]
  have l : wait u=k := by
    rw [wait,t,y]
    simp only [Board.after];omega
  have j := floor_time g a (by rw [size];omega) y
  have e := f.result
  rw [block,←List.append_assoc] at e
  rw [show (w++Log.raw z++block p u.layout.command.1).length=(w++Log.raw z).length+(m+3) by
    rw [List.length_append,size]] at b j
  dsimp only
  rw [t,r,l]
  exact ⟨y,flag e,j,b⟩

def headDate (n : Nat) := date p c n+wait (state p c n)
def boundary (n : Nat) := frontier c n+3*(m+3)

theorem separation (n : Nat) : frontier c n+9≤boundary c n ∧
    boundary c n+6≤frontier c (n+1) := by
  simp only [boundary,frontier,count,address,initialWidth]
  omega

theorem slot (n : Nat) :
    9*2^(boundary c n-6)≤headDate p c n ∧ headDate p c n<9*2^(boundary c n) := by
  obtain ⟨_,_,l,b⟩ := header p (ready p c n)
  have y := bound p c n
  have g : address (Ray.ROM.length m) ((state p c n).layout.count+(m+3))=boundary c n := by
    rw [(layout p c n).1,boundary,frontier]
    unfold address;omega
  have f : address (Ray.ROM.length m) (state p c n).layout.count=frontier c n := by
    rw [(layout p c n).1,frontier]
  rw [g] at l
  rw [Log.budget,Log.budget,g,f] at b
  rw [headDate]
  omega

theorem order (n : Nat) :
    date p c n<9*2^(boundary c n-6) ∧ 9*2^(boundary c n)≤date p c (n+1) := by
  have h := bound p c n
  have r := (inside p c n).1
  have l := separation c n
  have x := Nat.pow_le_pow_right (by decide : 0<2)
    (show frontier c n≤boundary c n-6 by omega)
  have y := Nat.pow_le_pow_right (by decide : 0<2)
    (show boundary c n≤frontier c (n+1)-6 by omega)
  omega

theorem early_report (n : Nat) :
    sample p c n (headDate p c n)=true ↔
      Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  have f := ready p c n
  obtain ⟨t,x,_,_⟩ := header p f
  rw [(layout p c n).1,f.fit.move] at x
  have a := (Finite.record p c (n+1)).1
  rw [Log.next_step (Finite.step p),Finite.step] at a
  rw [a] at x
  rw [raw,headDate,←Log.after_add,←installed,←t,index,x,bit_iff]
  rfl

end Rule30.Two.Six.Valve.Grid
