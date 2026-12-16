import Rule30.HiddenTileHollyNineSevenCycle

/-! The five source bits, padded by zeros, and their five occupancy
indicators are accessible as single Rule 30 cells in two consecutive
rows. The read locations depend on the cursor alone. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Seven

open Ivy.Fifo (Word line cursor)
open Atlas (Fits atStep)
open Ruler (frame)

abbrev Tap := Nat × Int

def positions : List (List Tap) := [
  [(56,23),(57,255),(56,62),(57,270),(56,-10),(57,276),(56,-51),(56,-49),(56,-44),(56,-42)],
  [(57,274),(57,255),(56,58),(57,270),(56,-51),(56,190),(56,-49),(56,190),(56,-44),(56,-42)],
  [(57,15),(57,255),(57,60),(56,308),(56,-51),(57,44),(57,31),(57,278),(56,-49),(56,-44)],
  [(56,51),(57,255),(56,-51),(56,119),(56,269),(56,1),(56,-49),(56,136),(56,-44),(57,-1)],
  [(56,145),(57,255),(57,149),(56,-5),(56,-13),(56,42),(56,130),(56,127),(56,-51),(56,-49)],
  [(56,21),(57,255),(57,-16),(56,28),(56,-10),(56,120),(56,-51),(56,-49),(56,-44),(56,-42)],
  [(56,44),(57,255),(56,-10),(56,2),(56,18),(56,58),(56,-51),(56,86),(56,-49),(56,-44)]]

def tap (j : Fin 7) (r : Fin 5) (flag : Bool) :=
  positions[j.val]![2*r.val+flag.toNat]!

def raw (x : Row) (p : Tap) := run x (952+p.1) (-784+p.2)
def sample (i : Phase) (p : Tap) :=
  (Rule30.Packet.evolve (packed (apply (opcode 5).pre i)) p.1).testBit
    (1048+p.2-↑p.1).toNat

def expected (w : Word) (r : Fin 5) (flag : Bool) : Bool :=
  if flag then decide (r.val<w.length) else w[r.val]?.getD false

set_option maxHeartbeats 40000000
set_option maxRecDepth 4000
set_option Elab.async false

private theorem bounds (j : Fin 7) (r : Fin 5) (b : Bool) :
    let p := tap j r b
    (p.1=56 ∨ p.1=57) ∧ -51≤p.2 ∧ p.2≤308 := by decide +revert +kernel

private theorem check (j : Fin 7) (i : Phase)
    (u : (books j).index ((books j).word i)=i) (r : Fin 5) (b : Bool) :
    sample i (tap j r b)=expected ((books j).word i) r b := by decide +revert +kernel

variable {x y : Row} {i : Phase} {w : Word}

theorem capture (g : Held x (turn (opcode 5) y) i) (j : Fin 7) (r : Fin 5) (b : Bool) :
    raw x (tap j r b)=sample i (tap j r b) := by
  let p := tap j r b
  have a : (p.1=56 ∨ p.1=57) ∧ -51≤p.2 ∧ p.2≤308 := bounds j r b
  obtain ⟨_,z,h,e⟩ := (flying g).launching.free
  have m := h.raw.after (m:=(1048+p.2-↑p.1).toNat+1) p.1 (by omega)
    (1048+p.2-↑p.1).toNat (by omega)
  have u := Ruler.same e p.1 (p.2-↑p.1) (by unfold rail;omega)
  rw [frame,frame,Int.sub_add_cancel] at u
  rw [show (-1048:Int)+↑p.1+↑(1048+p.2-↑p.1).toNat=p.2 by omega,←u,
    start,Fir.view_run,Fir.view,←run_add] at m
  change sample i p=run (Recurrent.frame x 5) (887+p.1) (-754+p.2) at m
  rw [show (-754:Int)+p.2= -784+p.2+6*↑(5:Nat) by omega,←resumed,
    show 13*5+(887+p.1)=952+p.1 by omega] at m
  exact m.symm

theorem Loaded.readCell (g : Loaded x w) (h : Fits books w) (n : Nat) (r : Fin 5) (b : Bool) :
    raw (run x (36861*n)) (tap (cursor source n) r b)=expected (line source w n) r b := by
  have q := (Aligned.after g (3*n)).ready
  rw [Nat.zero_add,probe,computed h,orbit,period,show 12287*(3*n)=36861*n by omega] at q
  have l : (books (cursor source n)).word (Atlas.label books w n)=line source w n := h n
  have u := check (cursor source n) (Atlas.label books w n) (by rw [l];rfl) r b
  rwa [l,←capture q] at u

theorem Loaded.occupied (g : Loaded x w) (h : Fits books w) (n : Nat) :
    run x (36861*n+1009) (-529)=true ↔ line source w n≠[] := by
  have u := g.readCell h n 0 true
  rw [show ∀j : Fin 7,tap j 0 true=(57,255) by decide,raw,←run_add] at u
  change run x (36861*n+1009) (-529)=decide (0<(line source w n).length) at u
  rw [u,decide_eq_true_eq,List.length_pos_iff]

end Rule30.HiddenTile.Holly.Home.Nine.Seven
