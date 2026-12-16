import Rule30.TagRelayApexStream
import Rule30.TagRelayApexSensor

/-!
A final read after any finite stationary program lands one site
farther east. The outgoing packet from there cannot touch site −884.
Only the program duration chooses the extra spins in this return.
-/
namespace Rule30.TagRelay.Apex.Selvedge
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)
set_option Elab.async false

def clocks (t : Nat) := 27*(t+12)%101
def offset (c : Nat) := 16702+86*c
def finish (c : Nat) := route reader (1292+7*c) (supply (carry c Fixed.lower))

def startup : Nat :=
  0x9fb037f45a2be1592d78c1196d3eb245c730d0774c898310a17facdf9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232fc9

def quiet (t : Nat) := if t<662 then startup.testBit t else bit (-165+10*↑(t-662:Nat))

variable {x : Row} {i : Nibble} {c t : Nat}

theorem padding (t : Nat) :
    clocks t≤100 ∧ (t+offset (clocks t)+662)%101=81 := by
  unfold clocks offset
  omega

theorem release (g : Ready x (finish c) i) :
    Ready (view (run x (offset c)) 1) Fixed.lower (turn c i) := by
  have a := home.arrived (n:=1292+7*c) (y:=carry c Fixed.lower) g (by omega)
  have d := Holly.Home.Sixteen.Ready.after (k:=c) (y:=Fixed.lower) a
  have e : Holly.Home.Sixteen.orbit
      (view (run x (3782+10*(1292+7*c))) (↑(1292+7*c:Nat)-1291)) c=
      view (run x (offset c)) 1 := by
    funext j
    rw [Holly.Home.Sixteen.orbit,Fir.view_run,←run_add,view,view,view,offset]
    congr 1 <;> omega
  rw [turn_phase]
  rwa [e] at d

private def samples : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,v => decide (v.testBit (661-t)=startup.testBit t) &&
      samples k (t+1) (Rule30.Packet.evolve v 1)

private theorem sound {k t v s : Nat} (h : samples k t v=true) (l : s<k) :
    (Rule30.Packet.evolve v s).testBit (661-(t+s))=startup.testBit (t+s) := by
  induction k generalizing t v s with
  | zero => omega
  | succ k ih =>
    rw [samples,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | zero => simpa [Rule30.Packet.evolve] using h.1
    | succ s =>
      rw [show t+s.succ=t+1+s by omega]
      exact ih h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem checked : samples 662 0 (Fixed.shared >>> 2421)=true := by decide +kernel

theorem before (g : Ready x Fixed.lower i) (h : t<662) :
    run x t (-885)=startup.testBit t := by
  have p : Rule30.Packet.Has x (-1546) 1323 (Fixed.shared >>> 2421) := by
    intro k u
    rw [Nat.testBit_shiftRight,g.base _ (by omega),Fixed.lower,if_neg (by omega)]
    congr 1;omega
  have e := (p.after t (m:=662-t) (by omega)) (661-t) (by omega)
  rw [show -1546+↑t+↑(661-t:Nat)= -885 by omega] at e
  rw [←e]
  simpa using sound checked h

theorem far (g : Ready x Fixed.lower i) (t : Nat) (j : Int) (l : j≤ -885) :
    run x (662+t) j=stock (90+t) (j+645-↑t) := by
  have e := (Fixed.transmit g).far t (j+645) (by omega)
  rwa [start,Fir.view_run,view,←run_add,show (-645:Int)+(j+645)=j by omega,stockAt] at e

theorem still (g : Ready x Fixed.lower i) (t : Nat) :
    run x t (-885)=quiet t := by
  rw [quiet]
  split
  · exact before g ‹_›
  · have e := far g (t-662) (-885) (by decide)
    rw [show 662+(t-662)=t by omega,stock] at e
    rw [e]
    exact bit.same (by omega)

theorem last (g : Ready x (finish c) i) (t : Nat) :
    run x (offset c+t) sensor=quiet t := by
  have e := still (release g) t
  rw [Fir.view_run,view,←run_add] at e
  exact e

end Rule30.TagRelay.Apex.Selvedge
