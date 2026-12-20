import Rule30.LampStopBorrowBellCarrierReset
import Rule30.Packet

/-!
A fixed western exterior survives arbitrary finite prehistory.
This is a property of every run which reaches the repeated
command with the given phase. It places no demands on the inputs
or events of the preceding computation.
-/
namespace Rule30.LampStop.Borrow.Bell.Carrier
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 8700000
set_option maxRecDepth 12000

variable {x : Row} {a : Bool} {t m : Nat}

theorem earlier (a : Bool) (m t : Nat)
    (h : Alike (run x t) (run (reel a) t) (radius a m)) :
    Alike x (reel a) (radius a (m+t)) := by
  induction t generalizing m with
  | zero => exact h
  | succ t ih =>
    rw [show m+(t+1)=m+1+t by omega]
    exact ih _ (pullback a m t h)

theorem original (h : Fits (run x (28*m)) (reel a)) :
    Alike x (reel a) (radius a (28*m)) := by
  rw [←Nat.zero_add (28*m)]
  apply earlier a 0 (28*m)
  intro i l
  have u : i≤0 := by unfold radius port at l;omega
  rw [h i u,rolling (x:=reel a) (a:=a) (fun _ _=>rfl) m i u]

def phase (a : Bool) : Int := if a then 0 else 103958
def stock (i : Int) := reel true (port true-(port true-i)%363832)

theorem repeats (i : Int) : stock (i-363832)=stock i := by
  rw [stock,stock,show (port true-(i-363832))%363832=(port true-i)%363832 by omega]

theorem agrees (i : Int) (l : i≤port true) : stock i=reel true i := by
  let r := port true-(port true-i)%363832
  have u : r≤port true := by unfold r;omega
  have p (n : Nat) : reel true (r-363832*↑n)=reel true r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show r-363832*↑(n+1:Nat)=r-363832*↑n-363832 by omega,every _ _ (by omega),ih]
  have g := p ((port true-i)/363832).toNat
  rw [show r-363832*↑((port true-i)/363832).toNat=i by unfold r;omega] at g
  exact g.symm

theorem align (a : Bool) (i : Int) (l : i≤port a) :
    reel a i=stock (i-phase a) := by
  cases a
  · have p : i≤ -5022 := l
    rw [show phase false=103958 by decide,agrees _ (by change _≤ -5028;omega)]
    change _=run (reel true) 0 (i-103958)
    rw [overlap _ (by change _≤ -5028;omega) 0,
      show i-103958+6=i-12994*↑(8:Nat) by omega,copies (seeded false) i l,
      show 0+4+3*8=28*1 by decide]
    exact (rolling (x:=reel false) (a:=false) (fun _ _=>rfl) 1 i (by omega)).symm
  rw [show phase true=0 by decide,Int.sub_zero,agrees _ l]

theorem uniform (h : Fits (run x (28*m)) (reel a)) (i : Int) (l : i≤radius a (28*m)) :
    x i=stock (i-phase a) := by
  rw [original h i l,align a i (by unfold radius at l;omega)]

theorem anyPrefix {f : Source} (e : ∀k,m≤k → f k=(a,false)) :
    let v := stream f 0
    (∀i,i≤radius a (28*m) → v i=stock (i-phase a)) ∧
    (∀i,0<i → v i=false) ∧
    ∀t,detector.fires (run v t) ↔ t%28=2 ∧ active (f (t/28))=true := by
  have h : Fits (stream f 0) (stream f 0) := fun _ _=>rfl
  have r := at_record h m
  have g : stream f (0+m)=reel a := same (fun k=>e _ (by omega))
  rw [g] at r
  refine ⟨uniform r,clear _ _,fun t=>?_⟩
  simpa only [Nat.zero_add] using scan h t

end Rule30.LampStop.Borrow.Bell.Carrier
