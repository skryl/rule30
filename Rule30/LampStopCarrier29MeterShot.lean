import Rule30.LampStopCarrier29MeterPacket

/-! The arriving trit launches the packet. One raw bit between the two stages controls its value. -/
namespace Rule30.LampStop.Carrier29.Meter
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

namespace Packet

variable {x : Row} {n j k : Nat} {a q b : Bool}

def Start (x : Row) (n j : Nat) (q b : Bool) : Prop :=
  x (1-↑n)=true ∧ frame x 1 (1-↑n)=false ∧
  strip x n 0=true ∧ (∀r,0<r → r<j → strip x n r=false) ∧
  strip x n j=q ∧ strip x n (j+1)=b

def Held (x : Row) (n j : Nat) (a q b : Bool) : Prop :=
  x (1-↑n)=false ∧ strip x n 0=(!a) ∧ strip x n 1=true ∧ strip x n 2=true ∧
  (∀r,3≤r → r<j → strip x n r=false) ∧ strip x n j=q ∧ strip x n (j+1)=(b ^^ q)

def select (x : Row) (n : Nat) (a : Bool) :=
  Quad.Pulse.Beat.Toggle.Meet.force (frame x 1) n (!a)

theorem low (x : Row) (n : Nat) :
    strip (frame x 1) n 1=(strip x n 1 ^^ (strip x n 0 || x (1-↑n))) := by
  unfold strip
  rw [Three.drift x 0,Ruler.origin]
  congr 3 <;> omega

theorem Start.zero (h : Start x n j q b) : frame x 1 (-↑n)=false := by
  have z : x (-↑n)=true := h.2.2.1
  rw [Three.drift x 0,Ruler.origin,z,show -↑n+(1:Int)=1-↑n by omega,h.1]
  rfl

theorem Start.full (h : Start x n j q b) : select x n true=frame x 1 := by
  funext r
  by_cases p : r= -↑n
  · rw [p,select,Quad.Pulse.Beat.Toggle.Meet.force,if_pos rfl,h.zero];rfl
  exact if_neg p

theorem Start.send (h : Start x n j q b) (l : 5≤j) :
    Held (select x n a) n j a q b := by
  have free (r : Nat) (m : 0<r) : strip (select x n a) n r=strip (frame x 1) n r := by
    unfold strip select Quad.Pulse.Beat.Toggle.Meet.force
    rw [if_neg (by omega)]
  obtain ⟨d,e,z,u,v,w⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [select,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega),e]
  · rw [strip,select,Quad.Pulse.Beat.Toggle.Meet.force,if_pos (by omega)]
  · rw [free _ (by decide),low,u _ (by decide) (by omega),z];rfl
  · rw [free _ (by decide),tick _ _ 0,u _ (by decide) (by omega),
      u _ (by decide) (by omega),z];rfl
  · intro r p m
    rw [free _ (by omega),show r=r-2+2 by omega,tick,
      u _ (by omega) (by omega),u _ (by omega) (by omega),u _ (by omega) (by omega)]
    rfl
  · rw [free _ (by omega),show j=j-2+2 by omega,tick,
      show j-2+2=j by omega,v,u _ (by omega) (by omega),u _ (by omega) (by omega)]
    simp
  · rw [free _ (by omega),show j+1=j-1+2 by omega,tick,show j-1+2=j+1 by omega,
      show j-1+1=j by omega,w,v,u _ (by omega) (by omega)]
    simp

theorem right (x : Row) (n z : Nat) :
    strip x (n+1) z=strip x n (z+1) := by
  unfold strip
  congr 1
  omega

theorem Held.release (h : Held x n (j+1) a q b) (l : 4≤j) :
    Line (frame x 1) (n+1) j a q b := by
  obtain ⟨d,r,s,t,u,v,w⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [right,low,s,r,d]
    cases a <;> rfl
  · rw [right,tick _ _ 0,t,s];rfl
  · rw [right,tick _ _ 1,u _ (by decide) (by omega),t,s];rfl
  · rw [right,tick _ _ 2,u _ (by decide) (by omega),u _ (by decide) (by omega),t];rfl
  · intro z p m
    rw [right,show z+1=z-1+2 by omega,tick,
      u _ (by omega) (by omega),u _ (by omega) (by omega),u _ (by omega) (by omega)]
    rfl
  · rw [right,show j+1=j-1+2 by omega,tick,show j-1+2=j+1 by omega,
      v,u _ (by omega) (by omega),u _ (by omega) (by omega)]
    simp
  · rw [right,tick _ _ j,w,v,u _ (by omega) (by omega)]
    simp [Bool.xor_assoc]

theorem Start.write (h : Start x n (6+2*k) q b) (a : Bool) :
    strip (frame (select x n a) (k+4)) n (7+2*k)=
      (b ^^ decide (k%2=0) ^^ (a && !q)) := by
  rw [show 6+2*k=5+2*k+1 by omega] at h
  have f := ((h.send (a:=a) (by omega)).release (by omega)).write
  rw [right,←Ruler.add,show 1+(k+3)=k+4 by omega,show 6+2*k+1=7+2*k by omega] at f
  exact f

theorem Start.toggle (h : Start x n (5+2*k) q b) (a : Bool) :
    strip (frame (select x n a) (k+3)) n (5+2*k)=
      (q ^^ decide (k%2=1) ^^ a) := by
  rw [show 5+2*k=4+2*k+1 by omega] at h
  have f := ((h.send (a:=a) (by omega)).release (by omega)).select
  rw [right,←Ruler.add,show 1+(k+2)=k+3 by omega,show 4+2*k+1=5+2*k by omega] at f
  exact f

end Packet
end Rule30.LampStop.Carrier29.Meter
