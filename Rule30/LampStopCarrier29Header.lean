import Rule30.LampStopCarrier29Run

/-! An actual 35-site periodic east edge. Clearing one physical bit forms the marker after six ticks. -/
namespace Rule30.LampStop.Carrier29
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def east (t i : Nat) : Bool :=
  (([0x456e1b217,0x369194f98,0x297d7b876,0x778284649,0x863675ff,0x6e5a9ca00,0x51e573d80,0x6d1e8e260,0x52d169bd8,0x6f2d97426,0x10f278b3d,0x7c8fc6ce2,0x3e83539b,0x62162ae74,0x5b99b51cb,0x24774ad3c,0x3f48bd2e3,0x40bec2f1a,0x30c1330d5,0x4cb1eecaa,0x3bcd113d5,0x443adde2a,0x3725221b5,0x48fefb94a,0x3e81047bd,0x4161c7442,0x319934b73,0x4d77ebc8e,0x3a88143e9][t%29]?).getD 0).testBit (i%35)

def header (fire : Bool) := if fire then 0x1b017 else 0x1b217

def tip (fire : Bool) (i : Nat) :=
  if i<20 then (header fire).testBit i else east 0 i

theorem tip_idle (i : Nat) : tip false i=east 0 i := by
  unfold tip
  split
  · rename_i l
    exact (show ∀u : Fin 20,(header false).testBit u.val=east 0 u.val by decide +kernel) ⟨i,l⟩
  rfl

theorem selector (i : Nat) :
    tip true i=(if i=9 then false else tip false i) ∧ tip false 9=true := by
  by_cases l : i<20
  · exact (show ∀u : Fin 20, tip true u.val=(if u.val=9 then false else tip false u.val) ∧
      tip false 9=true by decide +kernel) ⟨i,l⟩
  rw [tip,tip,if_neg l,if_neg l,if_neg (by omega : i≠9)]
  exact ⟨rfl,rfl⟩

private theorem east_next (t i : Nat) :
    east (t+1) i=(east t i ^^ (east t (i+1) || east t (i+2))) := by
  have h : ∀u : Fin 29,∀j : Fin 35,
      east (u.val+1) j.val=(east u.val j.val ^^ (east u.val (j.val+1) || east u.val (j.val+2))) := by
    decide +kernel
  have a := h ⟨t%29,by omega⟩ ⟨i%35,by omega⟩
  simp only [east,Nat.mod_mod,show (t%29+1)%29=(t+1)%29 by omega,
    show (i%35+1)%35=(i+1)%35 by omega,show (i%35+2)%35=(i+2)%35 by omega] at a
  exact a

private theorem east_pair (t : Nat) :
    Growth.triple (east t 1) (east t 0)=clock (23+t) := by
  have h : ∀u : Fin 29,Growth.triple (east u.val 1) (east u.val 0)=clock (23+u.val) := by
    decide +kernel
  have a := h ⟨t%29,by omega⟩
  simp only [east,Nat.mod_mod] at a
  exact a.trans (clock_congr (by omega))

def Ready (x : Row) (fire : Bool) := ∀i : Nat,x (-1+↑i)=tip fire i

theorem Ready.forever {x : Row} (h : Ready x false) (t : Nat) :
    trit x 2 t=clock (23+t) := by
  have g (s i : Nat) : frame x s (-1+↑i)=east s i := by
    induction s generalizing i with
    | zero => rw [Ruler.origin,h,tip_idle]
    | succ s ih =>
      rw [Three.drift,show -1+↑i+(1:Int) = -1+↑(i+1:Nat) by omega,
        show -1+↑i+(2:Int) = -1+↑(i+2:Nat) by omega,ih,ih,ih,east_next]
  rw [Quad.Pulse.Beat.Toggle.trit,
    show (2-↑(2:Nat):Int) = -1+↑(1:Nat) by decide,
    show (1-↑(2:Nat):Int) = -1+↑(0:Nat) by decide,g,g,east_pair]

private def near : Nat → Nat → Bool
  | 0,i => (header true).testBit i
  | t+1,i => near t i ^^ (near t (i+1) || near t (i+2))

private def trace (t : Nat) := Growth.triple (near t 1) (near t 0)

theorem Ready.release {x : Row} (h : Ready x true) :
    (∀t<6,trit x 2 t=clock (23+t)) ∧ Shows (frame x 6) 2 pulse := by
  have g (s i : Nat) (l : 2*s+i<20) : frame x s (-1+↑i)=near s i := by
    induction s generalizing i with
    | zero => rw [Ruler.origin,h,tip,if_pos (by omega),near]
    | succ s ih =>
      rw [Three.drift,show -1+↑i+(1:Int) = -1+↑(i+1:Nat) by omega,
        show -1+↑i+(2:Int) = -1+↑(i+2:Nat) by omega,ih _ (by omega),ih _ (by omega),
        ih _ (by omega),near]
  have r (t : Nat) (l : t<10) : trit x 2 t=trace t := by
    rw [Quad.Pulse.Beat.Toggle.trit,
      show (2-↑(2:Nat):Int) = -1+↑(1:Nat) by decide,
      show (1-↑(2:Nat):Int) = -1+↑(0:Nat) by decide,
      g _ _ (by omega),g _ _ (by omega),trace]
  constructor
  · intro t l
    rw [r _ (by omega)]
    exact (show ∀u : Fin 6,trace u.val=clock (23+u.val) by decide +kernel) ⟨t,l⟩
  intro t l
  have a := r (6+t) (by rw [show pulse.length=4 by rfl] at l;omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at a
  exact a.trans ((show ∀u : Fin pulse.length,trace (6+u.val)=pulse[u.val] by decide +kernel) ⟨t,l⟩)

end Rule30.LampStop.Carrier29
