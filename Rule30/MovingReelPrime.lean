import Rule30.MovingReelDetector
import Rule30.MovingReelLoop

/-! A handoff from five input letters to the stationary controller.
The only initialization parameter for the final transfer is D xor E.
Neither the answer nor its future trajectory is used by the loader. -/
namespace Rule30.MovingReel
open HiddenTile
open Packet Plan.Packed
open Routing.Op (readied LeftEq)

def introTape (u : Bool) (west : Row) :=
  Holly.write (encode u) (Holly.load twin (strip u west))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem seedCheck (u : Bool) (s : Register) (h : branch u s=true) :
    let w := Holly.width (socket u s)
    let z := join 1 25 (nozzle u) (Holly.data (socket u s))
    8≤w ∧ same z (nozzle u) 15=true ∧
      ∀ v : Fin 16, agree 7 (evolve (join 1 (25+w) z v.val) 15) (hand s)=true := by
  cases s;decide +revert +kernel

theorem supply.header {west : Row} (r : (device false).Present west) :
    Has west (-4) 4 15 := by
  intro i l
  have a : ∀ j : Fin 4,(device false).bits.testBit (18+j.val)=(15:Nat).testBit j.val :=
    by decide
  rw [←a ⟨i,l⟩,r _ (by change 18+i<22;omega)]
  congr 1
  change (-22:Int)+↑(18+i)= -4+↑i
  omega

variable {u : Bool} {x : Row} {west : Row} {s : Register}

theorem placeSeed (h : Holly.Held x (strip u west) (socket u s)) (g : branch u s=true)
    (r0 : (device false).Present west) : LeftEq (exitRow x) west ∧ s.placed (exitRow x) := by
  have a : Has x (-25) 25 (nozzle u) := by
    intro i l
    rw [h.base _ (by omega),strip,if_neg (by omega)]
    congr 1
    omega
  have b := a.append h.word
  obtain ⟨w,t,z⟩ := seedCheck u s g
  have e := deliver (d:=-10) (t:=15) (u:=nozzle u)
    (y:=fun j => west (j+6)) (x:=x) (n:=25+Holly.width (socket u s))
    (z:=join 1 25 (nozzle u) (Holly.data (socket u s)))
    (by rw [show (-10:Int)-↑(15:Nat)= -25 by decide]; exact b) (by
      intro j hj
      rw [h.base _ (by omega),strip,if_pos (by omega)]) t (by omega)
  obtain ⟨v,d⟩ := extra b 4
  have word : Has (run x 15) (-10) 7 (hand s) :=
    (d.after (m:=7) 15 (by omega)).replace (by decide) (z v)
  obtain ⟨r,q⟩ := Has.split (m:=3) word
  constructor
  · intro i hi
    by_cases l : i< -4
    · simpa [exitRow] using e (i-6) (by omega)
    have k := (r (i+4).toNat (by omega)).symm.trans (supply.header r0 (i+4).toNat (by omega))
    rw [show (-4:Int)+↑(i+4).toNat=i by omega,
      show (-10:Int)+↑(i+4).toNat=i-6 by omega] at k
    exact k
  intro i hi
  rw [q i hi,exitRow]
  congr 1
  omega

theorem primeRegister (g : Holly.Packet x (introTape u west) (digits s.a s.b s.c))
    (l : branch u s=true) (r0 : (device false).Present west) :
    let y := exitRow (Recurrent.frame x 794)
    LeftEq y west ∧ s.placed y := by
  have q := Holly.Packet.run (f:=encode u) (y:=Holly.load twin (strip u west)) g
  have r := Holly.Held.step (a:=twin) (y:=strip u west)
    (i:=Holly.entry (encode u (digits s.a s.b s.c))) q
  rw [←Recurrent.frame_add,show 792+Holly.cost twin=794 by decide] at r
  exact placeSeed r l r0

def priming (b c d e : Bool) (west : Row) :=
  Holly.loadAll (front b c d e) (introTape (d ^^ e) west)

def seedRow (a b c d e : Bool) (west : Row) := layout a b c (priming b c d e west)

theorem seedRow.starts (a b c d e : Bool) (west : Row)
    (r0 : (device false).Present west) :
      let x := MovingReel.station (seedRow a b c d e west)
      LeftEq x west ∧ (initial a b c d e).placed x := by
  let y := seedRow a b c d e west
  have h : Linked y (priming b c d e west) a b c := linked _ _ _ _
  have v : Holly.Packet (enter (run y 80))
      (Holly.loadAll (front b c d e ++ []) (introTape (d ^^ e) west)) (inlet (rule a b c)) := by
    rw [List.append_nil,←h.first]
    exact h.packet
  have r := Holly.execute (fs:=front b c d e) (gs:=[]) v
  rw [front.orders,show (front b c d e).length=9 by rfl,Holly.loadAll] at r
  have t := primeRegister (s:=initial a b c d e) r (chosen a b c d e) r0
  rw [←Recurrent.frame_add] at t
  rw [station.eq]
  exact t


def generated (a b c d e : Bool) (p : Program) := seedRow a b c d e (supply p 0)

theorem generated.station (a b c d e : Bool) (p : Program) :
    Station (MovingReel.station (generated a b c d e p)) p 0 (initial a b c d e) :=
  seedRow.starts a b c d e (supply p 0)
    (readied (y:=promote.load (route (p 0) (supply p 1))) (device.safe false) (supply.load p 0)).1

theorem generated.answer (a b c d e : Bool) (p : Program) :
    let x := generated a b c d e p
    let s := initial a b c d e
    run x 103081 (-47572)=s.c ∧ run x 103081 (-47571)=(!s.b) ∧
      run x 103081 (-47570)=(!s.a) ∧ run x 103095 (-47578)=s.answer := by
  have h := generated.station a b c d e p
  obtain ⟨u,v,w⟩ := Register.cells h.2
  have t := h.ready.result.1
  unfold MovingReel.station at t
  rw [Recurrent.translate,←run_add] at t
  exact ⟨u,v,w,t⟩

end Rule30.MovingReel
