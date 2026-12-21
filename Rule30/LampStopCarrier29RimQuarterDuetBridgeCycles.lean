import Rule30.LampStopCarrier29RimQuarterDuetBridgeStride
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRapid

/-! If the contact presents a periodic trit stream for an
unknown duration, every pair of physical rays to the west has a bounded
return exponent. The first two lanes below stand for the exposed trit.
Every other lane gives an actual western ray until departure, inclusive. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Cycles
open Rearm (West)
open Stride (sectionAt)
abbrev Stream := Nat → Carry

def lane (s : RingScan.Tape) (q : Stream) : Nat → Nat → Bool
  | 0,t => (q t).opened
  | 1,t => (q t).bit
  | i+2,0 => s i
  | i+2,t+1 => lane s q (i+2) t ^^ (lane s q (i+1) t || lane s q i t)
termination_by _ t => t

variable {x : Row} {n t i p k h : Nat} {q : Stream} {s : RingScan.Tape}

theorem follows (s : RingScan.Tape) (q : Stream) : Stride.Follows (lane s q) := by
  intro i
  funext t
  rw [Transit.Time.change,lane,Transit.Time.join]
  exact (show ∀a b : Bool,((a ^^ b) ^^ a)=b by decide) _ _

theorem actual (g : ∀u<t,trit x n u=q u) (i : Nat) :
    lane (West x n) q (i+2) t=frame x t (-↑(n+i:Nat)) := by
  induction t generalizing i with
  | zero => rw [lane,Ruler.origin];rfl
  | succ t ih =>
    have v := ih (fun u l => g u (by omega))
    rw [lane,v,Three.drift x t]
    match i with
    | 0 =>
      rw [lane,lane,←g t (by omega),Quad.Pulse.Beat.Toggle.trit,
        show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,
        show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
      cases frame x t (1-↑n) <;> cases frame x t (2-↑n) <;> rfl
    | 1 =>
      rw [v 0,lane,←g t (by omega),Quad.Pulse.Beat.Toggle.trit,
        show -↑(n+1:Nat)+1=(-↑(n+0:Nat):Int) by omega,
        show -↑(n+1:Nat)+2=(1-↑n:Int) by omega]
      cases frame x t (1-↑n) <;> cases frame x t (2-↑n) <;> rfl
    | j+2 =>
      rw [show j+2+1=j+1+2 by omega,v,v j,
        show -↑(n+(j+2):Nat)+1=(-↑(n+(j+1):Nat):Int) by omega,
        show -↑(n+(j+2):Nat)+2=(-↑(n+j:Nat):Int) by omega]

theorem translated (g : ∀u,q (u+p)=q u) (j t : Nat) :
    q (j+p*t)=q j := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,g,ih]

theorem starter (g : ∀u,q (u+p)=q u) (l : k<2^h) (s : RingScan.Tape) :
    Stride.Ready (lane s q) p 0 h (0+k) := by
  have d (i : Nat) (e : i≤1) (j : Nat) : Transit.Time.Degree (sectionAt (lane s q i) p j) 0 := by
    intro t
    rcases (by omega : i=0 ∨ i=1) with b|b <;>
      simp only [b,Transit.Time.diff,Transit.Time.change,sectionAt,lane,translated g,Bool.xor_self]
  exact ⟨fun i e j => (d i e j).period (Nat.two_pow_pos _),0,by omega,d 1 (Nat.le_refl _)⟩

theorem cycles (g : ∀u,q (u+p)=q u) (l : k<2^h) (s : RingScan.Tape)
    (v : i<2*k) (m : Nat) :
    lane s q (i+2) (p*(2^(h+k)*m))=s i := by
  have r := (starter g l s).extend k (follows s q)
  induction m with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,lane]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_add,Nat.add_comm (p * (2^(h+k)*m)),r.shift (i+2) (by omega),ih]

theorem restored (g : ∀u,q (u+p)=q u) (l : k<2^h) (m : Nat)
    (a : ∀u<p*(2^(h+k)*m),trit x n u=q u) :
    Agree (West (frame x (p*(2^(h+k)*m))) n) (West x n) (2*k) := by
  intro i v
  exact (actual a i).symm.trans (cycles g l _ v _)

end Adjust.Quarter.Duet.Bridge.Cycles
end Rule30.LampStop.Carrier29.Rim
