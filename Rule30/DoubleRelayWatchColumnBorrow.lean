import Rule30.DoubleRelayWatchColumnSwitch

/-!
An edit on the written high bit of the low digit affects the same
single-column receiver. Every earlier sample and every higher opening
digit are kept. No alternate receiver data are loaded.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window.Rig
open Recurrent

def cut (c : Rig) (a : Nat) (q : Bool) :=
  toggle (run (c.board a q 0) 11) (c.site-7)

variable {c : Rig} {k : Nat} (a : Nat) (q : Bool)

theorem sign (e : c.w=k+1) :
    run (c.board a q 0) 11 (c.site-7)=Layout.borrow a q ∧
    OutPort.Armed (OutPort.changed (c.packet a q))
      (OutPort.binary (a/2) k) (target c.age) ∧
    OutPort.changed (c.packet a q) 0=(!Layout.borrow a q) := by
  have h := c.armed a q
  rw [e,OutPort.binary] at h
  have g : OutPort.sign (OutPort.bit a) q=Layout.borrow a q := by
    rcases (show a%2=0 ∨ a%2=1 by omega) with p|p <;> cases q <;>
      simp [OutPort.sign,OutPort.bit,OutPort.minus,Layout.borrow,p]
  have b := h.next.2
  have r := h.read.2.2.high
  rw [gate,g] at r b
  obtain ⟨f,o⟩ := h.force
  rw [b] at o
  refine ⟨?_,f,o⟩
  rw [base]
  unfold place
  rw [translate,site,←r,OutPort.close]
  congr 1;omega

theorem cutAt (e : c.w=k+1) :
    run (c.cut a q) 2=place c.age k (OutPort.changed (c.packet a q)) := by
  have d : c.cut a q=fun i => toggle (OutPort.close (c.packet a q)) 4 (i-(c.site-11)) := by
    funext i
    rw [cut,toggle,toggle,OutPort.close,base]
    unfold place
    rw [translate,←site,show i-(c.site-11)-11=i-c.site by omega]
    simp only [show i-(c.site-11)=4 ↔ i=c.site-7 by omega]
  funext j
  rw [d,translate,place,OutPort.changed,Ruler.frame]
  congr 1
  rw [site,center,center,e]
  omega

theorem cutReport (e : c.w=k+1) (fit : a<2^c.w) :
    let v := OutPort.changed (c.packet a q)
    let b := !Layout.borrow a q
    OutPort.opening v k=a/2 ∧
    OutPort.closing v k+b.toNat=a/2+2^k*(b && decide (a/2=0)).toNat ∧
    Report (c.cut a q) (b && decide (a/2=0)) (2+13*k+lag c.age) := by
  have l : a/2<2^k := by
    rw [e,Nat.pow_succ] at fit
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr fit
  obtain ⟨_,h,g⟩ := sign a q e
  obtain ⟨v,u,z⟩ := OutPort.subtract h l
  rw [u,g] at z
  obtain ⟨p,f⟩ := openBank h l
  rw [← cutAt _ _ e,←run_add] at p f
  rw [g] at f
  refine ⟨v,z,?_⟩
  rw [← f]
  exact late (((c.boardBlank a q 0).run _).edit _) (by unfold age;omega) p

theorem signEdit (y : Nat) (e : c.w=k+1) (fit : a<2^c.w) (ok : y+1≤c.capacity) :
    let x := c.input a y q
    let v := Layout.flip q (y+1)
    run x (y+12) (c.site-7)=Layout.borrow a v ∧
      History x (y+12) (c.site-7) (decide (a=1 ∨ a=0 ∧ v=false)) (c.date (y+1)) := by
  have h : run (c.input a y q) (y+12)=run (c.board a (Layout.flip q (y+1)) 0) 11 := by
    rw [form,show y+12=y+1+11 by omega,run_add,reach]
  refine ⟨by rw [h];exact (sign a _ e).1,?_⟩
  apply splice (c.feedback a y q fit ok) (by unfold date time;omega) (by have := c.clear;omega)
  rw [h,show c.date (y+1)-(y+12)=2+13*k+lag c.age by unfold date time;omega]
  have z (b : Bool) :
      decide (a=1 ∨ a=0 ∧ b=false)=(!Layout.borrow a b && decide (a/2=0)) := by
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [Layout.borrow] <;> omega
  rw [z]
  exact (cutReport a _ e fit).2.2

end Rule30.Two.Feedback.Five.Watch.Window.Rig
