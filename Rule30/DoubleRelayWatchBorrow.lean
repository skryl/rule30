import Rule30.DoubleRelayWatchWrite

/-!
The high bit actually written in digit zero is the borrow wire.
An intervention on that one bit alone flips the carry entering
the higher digits, preserving their opening value and the fixed
alarm date. This is downstream of the first Y test.
-/
namespace Rule30.Two.Feedback.Five.Watch.Layout
open Recurrent

def cut (c : Layout) (a : Nat) (q : Bool) :=
  toggle (run (c.board a q 0) 11) (c.station-7)

def borrow (a : Nat) (q : Bool) := q && decide (a%2=0)

variable (c : Layout) (a : Nat) (q : Bool)

theorem cutAt : OutPort.changed (c.packet a q)=fun j => run (c.cut a q) 2 (j+c.station-9) := by
  have d : toggle (OutPort.close (c.packet a q)) 4=
      fun i => c.cut a q (i-(11-c.station)) := by
    funext i
    rw [cut,toggle,toggle,OutPort.close]
    unfold board
    rw [translate,head,zero,rawZero,Int.natCast_zero,Int.sub_zero,
      show i-(11-c.station)-c.station=i-11 by omega]
    simp only [show i-(11-c.station)=c.station-7 ↔ i=4 by omega]
  funext j
  rw [OutPort.changed,d,Ruler.frame,translate]
  congr 1;omega

variable {c a} {k : Nat}

theorem cutLand (e : c.width=k+1) :
    c.land (c.cut a q) 11=OutPort.front (OutPort.changed (c.packet a q)) k := by
  funext j
  rw [land,e,cutAt,OutPort.front]
  have h : (fun i => run (c.cut a q) 2 (i+c.station-9))=
      fun i => run (c.cut a q) 2 (i-(9-c.station)) := by
    funext i;congr 1;omega
  rw [h,translate,← run_add,show 13*(k+1)-11=2+13*k by omega]
  congr 1;omega

theorem digit (e : c.width=k+1) :
    run (c.board a q 0) 11 (c.station-7)=borrow a q ∧
    OutPort.step (c.packet a q) 0=borrow a q ∧
    OutPort.Armed (OutPort.changed (c.packet a q)) (OutPort.binary (a/2) k) c.output ∧
    OutPort.changed (c.packet a q) 0=(!borrow a q) := by
  have h := c.armed a q
  rw [e,OutPort.binary] at h
  have g : OutPort.sign (OutPort.bit a) q=borrow a q := by
    rcases (show a%2=0 ∨ a%2=1 by omega) with p|p <;> cases q <;>
      simp [OutPort.sign,OutPort.bit,OutPort.minus,borrow,p]
  have b := h.next.2
  have r := h.read.2.2.high
  rw [gate,g] at r b
  obtain ⟨f,o⟩ := h.force
  rw [b] at o
  refine ⟨?_,b,f,o⟩
  unfold board
  rw [translate,head,zero,rawZero,Int.natCast_zero,Int.sub_zero,← r,OutPort.close]
  congr 1;omega

theorem diverted (e : c.width=k+1) (fit : a<2^c.width) :
    let x := c.cut a q
    let b := !borrow a q
    let v := OutPort.changed (c.packet a q)
    OutPort.opening v k=a/2 ∧
    OutPort.closing v k+b.toNat=a/2+2^k*(c.land x 11 0).toNat ∧
    c.land x 11 0=(b && decide (a/2=0)) ∧
    ∀ t, detector.fires (run x t) ↔ 11+t=c.date 0 ∧ b=true ∧ a/2=0 := by
  obtain ⟨_,_,h,g⟩ := digit (a:=a) q e
  have l : a/2<2^k := by
    rw [e,Nat.pow_succ] at fit
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr fit
  obtain ⟨v,u,z⟩ := OutPort.subtract h l
  rw [g,← cutLand q e] at u z
  have r := (OutPort.terminal h l).1
  rw [← cutLand q e] at r
  have p : ∀ j<c.station-11, c.cut a q j=run (c.board a q 0) 11 j := by
    intro j hj;rw [cut,toggle,if_neg (by omega)]
  refine ⟨v,z,u,?_⟩
  intro t
  rw [resumed (u:=11) fit (by omega) p r t,u,Bool.and_eq_true,decide_eq_true_eq]

theorem effect (e : c.width=k+1) (fit : a<2^c.width) (t : Nat) :
    detector.fires (run (c.cut a q) t) ↔
      11+t=c.date 0 ∧ (a=1 ∨ a=0 ∧ q=false) := by
  rw [(diverted q e fit).2.2.2 t]
  cases q <;> simp [borrow] <;> omega

end Rule30.Two.Feedback.Five.Watch.Layout
