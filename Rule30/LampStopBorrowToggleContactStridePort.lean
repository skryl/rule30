import Rule30.LampStopBorrowToggleContactStride

/-!
Each sparse poll restores the receiver's whole seed, along with any
specified finite number of further western cells. The input bit is
copied on every earlier poll. On the final poll it is conditionally
inverted. The incoming controller may be high or low.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
open Ruler (frame)
open Packet (Has agree evolve)
open Weighted (chunk)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

def seed (b : Bool) := Port.seed ^^^ b.toNat
def stock (b l v : Bool) := Plan.Packed.join 1 49 (seed b) (Parity.phase l v)
def drive (b : Bool) (t : Nat) := Port.drive t ^^^ b.toNat
def output (b l v : Bool) := b ^^ (l && !v)

def stride (N : Nat) := 2^(49+N)
def stepTime (N k : Nat) := 96*stride N*k

structure Ready (z : Row) (j : Int) (n : Nat) (v b : Bool) : Prop where
  active : Active z (j-144) (96*n)
  phase : ∀k,k≤n → Has (frame z (96*k)) (j-144) 16 (Parity.phase (decide (k=n)) v)
  plate : Has z (j-193) 49 (seed b)

theorem common : ∀b l v : Bool,∀k : Fin 42,
    let u := chunk 65 (stock b l v) (k.val/3)
    2+2*(k.val%3)≤u.1 ∧ agree 2 (evolve u.2 (k.val%3)) (drive b k.val)=true := by
  decide +kernel

theorem final : ∀b l v : Bool,
    let u := chunk 65 (stock b l v) 14
    0<u.1 ∧ u.2.testBit 0=output b l v := by decide +kernel

variable {x z : Row} {n k N : Nat} {j : Int} {l v b : Bool}

theorem prepare (h : At x j n v) (u : ∀i,j-144≤i → z i=frame x 102 i)
    (p : Has z (j-193) 49 (seed b)) : Ready z j n v b := by
  refine ⟨?_,?_,p⟩
  · intro i r w t e
    rw [Ruler.same u _ _ r,Ruler.same u _ _ r,←Ruler.add,←Ruler.add]
    let a := (i-(j-144)).toNat
    have d := h.drive (k:=102+(t+96)) (by unfold poll;omega) a (by unfold a;omega)
    have f := h.drive (k:=102+t) (by unfold poll;omega) a (by unfold a;omega)
    rw [clock,show (102+(t+96))%96=(102+t)%96 by omega] at d
    rw [clock] at f
    rw [←show j-144+↑a=i by unfold a;omega]
    exact d.symm.trans f
  intro r e i w
  rw [Ruler.same u _ _ (by omega),←Ruler.add,show 102+96*r=poll r by unfold poll;omega,Parity.phase]
  split
  · rename_i a
    rw [decide_eq_true_eq] at a
    rw [a]
    exact h.output _ w
  rename_i a
  rw [decide_eq_true_eq] at a
  exact h.before (by omega : r<n) _ w

theorem sample (p : Has z (j-193) 65 (stock b l v)) :
    (∀t,t<42 → Has (frame z t) (j-193) 2 (drive b t)) ∧
    frame z 42 (j-193)=output b l v := by
  constructor
  · intro t e
    obtain ⟨w,u⟩ := common b l v ⟨t,e⟩
    have q := Dial.advance (b:=2) (clip p (t/3) (by dsimp at w;omega)) (t%3) w
    rw [←Ruler.add,show 3*(t/3)+t%3=t by omega] at q
    exact q.replace (Nat.le_refl _) u
  obtain ⟨w,u⟩ := final b l v
  rw [clip p 14 w 0 w,show j-193+↑(0:Nat)=j-193 by omega] at u
  exact u

theorem Ready.rewind (h : Ready z j (stride N*n) v b) (e : k≤n) :
    Window (frame z (stepTime N k)) z (j-144) (49+N) := by
  apply h.active.window
  unfold stride
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e

theorem Ready.stock (h : Ready z j (stride N*n) v b) (e : k≤n) :
    Has (frame z (stepTime N k)) (j-193) 65 (Stride.stock b (decide (k=n)) v) := by
  have p : Has (frame z (stepTime N k)) (j-193) 49 (seed b) := by
    intro i l
    rw [h.rewind e _ (by omega) (by omega)]
    exact h.plate i l
  refine p.append (m:=16) (b:=Parity.phase (decide (k=n)) v) ?_
  have a := h.phase _ (Nat.mul_le_mul_left (stride N) e)
  have w : 0<stride N := Nat.two_pow_pos _
  rw [←Nat.mul_assoc,show decide (stride N*k=stride N*n)=decide (k=n) by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨Nat.eq_of_mul_eq_mul_left w,fun z => by rw [z]⟩] at a
  rw [show j-193+↑(49:Nat)=j-144 by omega]
  exact a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
