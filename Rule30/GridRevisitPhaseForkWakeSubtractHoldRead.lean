import Rule30.GridRevisitPhaseForkWakeSubtractHoldPort
import Rule30.GridRevisitPhaseForkWakeSubtractHoldWest

/-!
The same moving register that tests for a break still carries the
entire wait. The inverse here describes the information in its raw
trace and is external. A one-cell intervention before the first
break redirects the complete future register trace.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
open Arithmetic (Tape)
open TrackSpool.Quotient.Delay hiding blank
open Loop (port)
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500

def bus (k : Nat) (c : Bool) (n : Nat) := Lane.lane (row k c) port n
def lens (c : Bool) (n : Nat) := Lane.lens port (First.pad.out c) n
def pickup (k : Nat) (c : Bool) : Tape := fun i =>
  Lane.sense (live k c (i/2+1)) i
def site (k t : Nat) := port+↑(Dial.date k)-↑t
def physical (k : Nat) (c : Bool) (t : Nat) : Digit :=
  (run (load k c) (Dial.date k+t) (site k t),
   run (load k c) (Dial.date k+t) (site k t+1))

theorem stage (k : Nat) (c : Bool) {n : Nat} (h : n≤3) :
    bus k c n=lens c n (counter.state k) := by
  have b : HiddenTile.Strip (row k c) port 6 (First.pad.out c) := (ready k c).launch.2
  rw [bus,Lane.hardware b (by omega : 2*n≤6),west,state]
  rfl

theorem exact (k : Nat) (c : Bool) {n : Nat} (h : n≤3) (m : Nat) :
    counter.decode (lens c n) (bus k c n) m=k%2^m := by
  apply counter.read (Lane.law port (First.pad.out c) n)
  intro i _
  rw [stage _ _ h]
  rfl

theorem read (k : Nat) (c : Bool) (m : Nat) :
    counter.decode (lens c 1) (pickup k c) m=k%2^m := by
  have e : pickup k c=bus k c 1 := by
    funext i
    rw [pickup,bus,Lane.serial,Lane.pairs,show port-1+2*↑(1:Nat)=port+1 by omega]
    rfl
  rw [e]
  exact exact k c (by decide) m

theorem switch (k : Nat) (c : Bool) {n : Nat} (h : n≤3) (i : Nat) :
    bus (k+2^i) c n (counter.tap i)=(!bus k c n (counter.tap i)) := by
  rw [stage _ _ h,stage _ _ h]
  exact counter.flip (Lane.law port (First.pad.out c) n) k i

theorem observe (k : Nat) (c : Bool) (t : Nat) :
    physical k c t=live k c t := by
  unfold physical live row
  rw [readAt,later,later,site]
  congr 2 <;> omega

theorem alarm (k : Nat) (c : Bool) :
    (∃t,physical k c (t+1)≠physical k c t) ↔ 0<k := by
  simp only [observe]
  exact detect k c

theorem long (r : Nat) :
    ∃k t,0<k ∧ r<t ∧ ∀c, Break k c t ∧ ∀u,u<t → ¬Break k c u := by
  let i := 2*r+2
  refine ⟨offset i 0,stamp i,?_,?_,fun c=>first _ _ _⟩
  · simp only [offset,Nat.mul_zero,Nat.add_zero];exact Nat.two_pow_pos _
  have a := (bounded i).1
  unfold stamp i at *
  omega

theorem write {k t : Nat} (c d : Bool) (h : ∀b,live k b t=(false,b)) (m : Nat) :
    let y := run (row k c) t
    let j := port-↑t
    y (j+1)=c ∧ readAt (put y (j+1) d) (j+1) m=live k d (t+m) := by
  let j := port-↑t
  have init (b : Bool) :
      run (row k b) t j=false ∧ run (row k b) t (j+1)=b := by
    have g := h b
    rw [live,readAt,show port+1-↑t=j+1 by unfold j;omega,
      show j+1-1=j by omega,Prod.mk.injEq] at g
    exact g
  have agree (i : Int) (l : i≤j+1) :
      put (run (row k c) t) (j+1) d i=run (row k d) t i := by
    by_cases a : i=j+1
    · rw [put,if_pos a,a,(init d).2]
    rw [put,if_neg a]
    by_cases b : i=j
    · rw [b,(init c).1,(init d).1]
    apply light_cone
    intro s _ w
    have z := congrFun ((west k c).trans (west k d).symm) (port-1-s).toNat
    rw [Time.west,Time.west,show port-1-↑(port-1-s).toNat=s by unfold j at *;omega] at z
    exact z
  have e (i : Int) (l : i+↑m≤j+1) :
      run (put (run (row k c) t) (j+1) d) m i=run (row k d) (t+m) i := by
    rw [run_add]
    exact light_cone (fun s _ w=>agree s (by omega))
  refine ⟨(init c).2,?_⟩
  change readAt (put (run (row k c) t) (j+1) d) (j+1) m=_
  rw [live,readAt,readAt,e _ (by omega),e _ (by omega),
    show j+1-↑m=port+1-↑(t+m:Nat) by unfold j;omega]

theorem intervene (i m t r : Nat) (h : t≤stamp i) (c d : Bool) :
    let k := offset i m
    let y := run (row k c) t
    let j := port-↑t
    y (j+1)=c ∧ readAt (put y (j+1) d) (j+1) r=live k d (t+r) :=
  write c d (fun b=>held i m b t h) r

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
