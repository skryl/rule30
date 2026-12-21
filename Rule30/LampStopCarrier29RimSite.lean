import Rule30.LampStopCarrier29RimParity
import Rule30.LampStopCarrier29RimOutput

/-! Align the position and polarity of one untimed sensor, even for a program whose
internal commands temporarily disturb the clock. -/
namespace Rule30.LampStop.Carrier29.Rim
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

namespace Output

def shift (x : Row) (n : Nat) : Row := fun j => x (j-↑n-1)

theorem translation (x : Row) (n t : Nat) (j : Int) :
    run (shift x n) t j=run x t (j-↑n-1) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
        show j-1-↑n-1=j-↑n-1-1 by omega,show j+1-↑n-1=j-↑n-1+1 by omega]

variable {x : Row} {n p t k j D T : Nat} {b : Bool}

theorem tagged (a : Stock (frame x t) (n+293*block t 0) (p+9*block t 0+t)) :
    stamp (run (shift x n) t) 0 ↔
      t+2=293*block t 0 ∧ (p+9*block t 0+t)%58=0 := by
  let q := block t 0
  let r := t+295-293*q
  have l : 1≤r := by unfold r q block;omega
  have u : r≤293 := by unfold r q block;omega
  have eq (i : Nat) (h : i<14) :
      run (shift x n) t (-↑(0:Nat)-294-↑i)=(pair (p+9*q+t)).testBit (r+i) := by
    rw [translation,←pair_bit a _ (by omega),Ruler.frame]
    congr 1
    unfold r q block
    omega
  rw [←show r=293 ↔ t+2=293*block t 0 by unfold r q block;omega,←unique _ _ l u]
  exact ⟨fun f i h => (eq i h).symm.trans (f i h),fun f i h => (eq i h).trans (f i h)⟩

theorem localRead (e : t+2=293*j) :
    seen (run (shift x n) t) 0=trit x (n+293*j) t := by
  rw [seen,translation,translation,Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame]
  rw [show (1-↑(0:Nat)-↑n-1:Int)=2-↑(n+293*j:Nat)+↑t by omega,
      show (-↑(0:Nat)-↑n-1:Int)=1-↑(n+293*j:Nat)+↑t by omega]

theorem firstAt (a : Stock x n p) (h : Wave x n p D b) (e : D+2=70*j) :
    First (shift x n) (D+223*j) (!(b ^^ odd j)) := by
  have f := h j
  have k : block (D+223*j) 0=j := by unfold block;omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have z : Stock (frame x (D+223*j)) (n+293*block (D+223*j) 0)
        (p+9*block (D+223*j) 0+(D+223*j)) := by
      rw [k]
      exact (a.drop j).until f.prior
    exact (tagged z).mpr (by rw [k];exact ⟨by omega,f.aligned⟩)
  · rw [localRead (j:=j) (by omega)]
    have q := f.raw.2
    rw [mode_congr (p:=0) f.aligned] at q
    exact q
  · have r := f.raw.1
    rw [Ruler.frame] at r
    rw [translation,←r]
    congr 1
    omega
  intro i l
  have q := h (block i 0)
  have v : i<D+223*block i 0 := by unfold block;omega
  rintro ⟨s,r⟩
  have g := (a.drop (block i 0)).until (t:=i) (fun c u => q.prior _ (by omega))
  obtain ⟨u,d⟩ := (tagged g).mp s
  rw [localRead u,q.prior _ v,mode_congr (p:=0) d] at r
  exact r rfl

def distance (T : Nat) := Back.guard T+1+(93+43*T+139*Back.guard T)%140
def scale (T : Nat) := (T+3888+223*distance T)/70

theorem geometry (T : Nat) :
    Back.guard T<distance T ∧ distance T≤Back.guard T+140 ∧
    T+3888+223*distance T=70*scale T ∧ (distance T+scale T)%2=1 := by
  unfold scale distance
  refine ⟨by omega,by omega,?_,?_⟩ <;> omega

def receiver (x : Row) (n T : Nat) := shift x (n+5410+293*distance T)
def deadline (T k : Nat) := T+3886+223*distance T+223*scale T+8497*k

theorem measured (h : Rearm.Machine (frame x T) n (70*k+b.toNat) tail) :
    First (receiver x n T) (deadline T k) (b ^^ odd k) := by
  obtain ⟨l,_,d,g⟩ := geometry T
  obtain ⟨s,v⟩ := live h l
  have c : (70*k+b.toNat)/2=35*k := by cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  have a : odd (70*k+b.toNat)=b := by
    cases b <;> simp [odd,show (70*k)%2=0 by omega,show (70*k+1)%2=1 by omega]
  rw [c,a] at v
  have e := firstAt (j:=scale T+29*k) s v (by omega)
  have f : (!(b ^^ odd (distance T) ^^ odd (scale T+29*k)))=(b ^^ odd k) := by
    by_cases z : distance T%2=1 <;> by_cases r : k%2=1 <;> cases b
    all_goals
      first | simp [odd,z,r,show (scale T+29*k)%2=0 by omega]
            | simp [odd,z,r,show (scale T+29*k)%2=1 by omega]
  rw [f,show T+(3886+58*(35*k))+223*distance T+223*(scale T+29*k)=deadline T k by
    unfold deadline;omega] at e
  exact e

end Output
end Rule30.LampStop.Carrier29.Rim
