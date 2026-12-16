import Rule30.MovingReelFiniteSignal

/-! Reverse a pure western half-line using a cycle of five synchronization marks. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open Rotor.Front.Pair.Compass (bit)
open Rotor.Front.Pair
open Routing.Sync (slide Strip undo Mark)
open Ruler (frame)

def field101 (s : Int) : Row := fun i => bit (s+i)
def westPhase (n : Nat) : Int := 1684-10*↑n
def cut (n : Nat) : Int := -928-51*↑(n/5:Nat)-
  (if n%5=0 then 0 else if n%5=1 then 22 else if n%5=2 then 29 else if n%5=3 then 34 else 38)

theorem field101.frame (s : Int) (t : Nat) (i : Int) :
    Ruler.frame (field101 s) t i=bit (s+i+11*↑t) := by
  have e : field101 s=view (Compass.stock 0) (s-95) := by
    funext j
    rw [field101,view,Compass.stock,show 95+(s-95+j)+11*↑(0:Nat)=s+j by omega]
  rw [e,Ruler.frame,view_run,view,show s-95+(i+↑t)=s-95+i+↑t by omega,
    ←show Ruler.frame (Compass.stock 0) t (s-95+i)=run (Compass.stock 0) t (s-95+i+↑t) by rfl,Compass.DoubleTape.phase,Compass.stock,
    show 95+(s-95+i)+11*↑(0+t:Nat)=s+i+11*↑t by omega]

theorem step (n : Nat) : cut (n+1)+4≤cut n := by
  unfold cut
  omega

theorem mark (n : Nat) : Mark (slide (field101 (westPhase (n+1))) 1) (cut (n+1)+1) := by
  let p := cut (n+1)+1
  let s := westPhase (n+1)
  have q : (s+p+11)%101=29 ∨ (s+p+11)%101=12 ∨ (s+p+11)%101=98 ∨
      (s+p+11)%101=84 ∨ (s+p+11)%101=61 := by
    unfold s p cut westPhase
    omega
  change Mark (frame (field101 s) 1) p
  rw [Routing.Sync.Mark,field101.frame,field101.frame,field101.frame]
  have ok (r : Fin 101) (g : r.val=29 ∨ r.val=12 ∨ r.val=98 ∨ r.val=84 ∨ r.val=61)
      (e : (s+p+11)%101=r.val) :
      bit (s+p+11*↑(1:Nat))=false ∧ bit (s+(p+1)+11*↑(1:Nat))=true ∧
      bit (s+(p+2)+11*↑(1:Nat))=false := by
    rw [bit.same (j:=r.val) (by omega),bit.same (i:=s+(p+1)+11*↑(1:Nat)) (j:=r.val+1)
      (by omega),bit.same (i:=s+(p+2)+11*↑(1:Nat)) (j:=r.val+2) (by omega)]
    clear e
    decide +revert +kernel
  exact ok ⟨((s+p+11)%101).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)

theorem back {x : Row} (t n : Nat)
    (h : ∀i≤cut n,run x t i=field101 (westPhase n) i) :
    ∀i≤cut (n+t),x i=field101 (westPhase (n+t)) i := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [show n+(t+1)=n+1+t by omega]
    apply ih
    intro i l
    let p := cut (n+1)+1
    let z := field101 (westPhase (n+1))
    have b := step n
    have a (j : Int) (u : j<p+3) :
        slide (run x t) 1 j=slide z 1 j := by
      change run (run x t) 1 (j+↑(1:Nat))=frame (field101 _) 1 j
      rw [←run_add,h _ (by unfold p at u;omega),field101.frame,field101]
      apply bit.same
      unfold westPhase
      omega
    have q : Strip (slide z 1) (slide (run x t) 1) (slide z 1) i (p+3) :=
      ⟨a,fun j _ => a j⟩
    exact (undo q (mark n) (by unfold p;omega)).same i (by unfold p;omega)

theorem western (d : Dock) (k : Nat) (v : Bool) :
    ∀i≤cut (launch d k),seed d k v i=field101 (westPhase (launch d k)) i := by
  have base (i : Int) (l : i≤cut 0) : run (seed d k v) (launch d k) i=field101 (westPhase 0) i := by
    rw [show cut 0= -928 by decide] at l
    have e := (released d k v).1 (i+863) (by omega)
    rw [view,show (-863:Int)+(i+863)=i by omega,Nine.low,if_pos (by omega),Compass.stock] at e
    rw [e,field101,westPhase]
    apply bit.same
    omega
  simpa only [Nat.zero_add] using back _ _ base

end Finite
end Retry
end Rule30.MovingReel
