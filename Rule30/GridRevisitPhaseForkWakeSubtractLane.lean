import Rule30.GridRevisitPhaseForkWakeSubtractSingle

/-!
A serial stream is not lost when passed through a staggered lane.
The incoming pairs drive the new lane's running two-cell state. In
right-to-left bit order, the induced map is unitriangular, even if
the observation lane is several steps downstream. The only extra
hypothesis on the starting row is a fixed finite eastern header.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Lane
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open Arithmetic (Transform Unitriangular Tape)
open TrackSpool.Quotient.Delay
open HiddenTile (Strip)
open HiddenTile.Relay (put)
set_option maxHeartbeats 2500000

def tick (n i : Nat) := i/2+n
def site (j : Int) (n i : Nat) := j-1-↑i+↑(tick n i)
def lane (x : Row) (j : Int) (n : Nat) : Tape := fun i => run x (tick n i) (site j n i)
def pairs (x : Row) (j : Int) (n t : Nat) := readAt x (j-1+2*↑n) (t+n)
def sense (d : Digit) (i : Nat) := if i%2=0 then d.2 else d.1
def load (j : Int) (word : Nat) (v : Tape) : Row := fun r =>
  if r<j then v (j-1-r).toNat else word.testBit (r-j).toNat
def lens (j : Int) (word n : Nat) : Transform := fun v => lane (load j word v) j n

theorem serial (x : Row) (j : Int) (n i : Nat) :
    lane x j n i=sense (pairs x j n (i/2)) i := by
  rw [lane,site,tick,pairs,sense,readAt]
  split <;> dsimp only <;> congr 1 <;> omega

theorem transducer (x : Row) (j : Int) (n t : Nat) :
    pairs x j (n+1) t=send (pairs x j n t) (readAt x (j+2*↑n+1) (t+n)) := by
  rw [pairs,pairs,show j-1+2*↑(n+1:Nat)=j+2*↑n+1 by omega,←Nat.add_assoc,
    LampStop.Borrow.localStep,show j+2*↑n-1=j-1+2*↑n by omega]

theorem run_right (x y : Row) (s : Int) (t : Nat)
    (h : ∀i,s<i → i≤s+2*↑t → x i=y i) :
    (run x t (s+↑t) ^^ run y t (s+↑t))=(x s ^^ y s) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have e (i : Int) (l : s+↑t<i) (r : i≤s+↑t+2) : run x t i=run y t i :=
      light_cone (fun a b d=>h _ (by omega) (by omega))
    rw [run,run,Rule30.step,Rule30.step,localRule,localRule,
      show s+↑(t+1:Nat)-1=s+↑t by omega,e (s+↑(t+1:Nat)) (by omega) (by omega),
      e (s+↑(t+1:Nat)+1) (by omega) (by omega)]
    have f := ih (fun i l r => h i l (by omega))
    rwa [show ∀a b c : Bool,(a ^^ c ^^ (b ^^ c))=(a ^^ b) by decide]

theorem law (j : Int) (word n : Nat) : Unitriangular (lens j word n) := by
  intro u v i h
  have e (r : Int) (l : j-1-↑i<r) :
      load j word u r=load j word v r := by
    by_cases b : r<j
    · rw [load,load,if_pos b,if_pos b,h _ (by omega)]
    rw [load,load,if_neg b,if_neg b]
  unfold lens lane site
  rw [run_right _ _ _ _ (fun r l _=>e r l),load,load,
    if_pos (by omega),if_pos (by omega),show (j-1-(j-1-↑i)).toNat=i by omega]

theorem hardware {x : Row} {j : Int} {width word : Nat} (z : Strip x j width word)
    {n : Nat} (a : 2*n≤width) :
    lane x j n=lens j word n (Time.west x j) := by
  funext i
  rw [lane,lens,lane]
  apply light_cone
  intro r l h
  rw [load]
  by_cases b : r<j
  · rw [if_pos b,Time.west,show j-1-↑(j-1-r).toNat=r by omega]
  rw [if_neg b]
  unfold site tick at h
  have e := z (r-j).toNat (by omega)
  rwa [show j+↑(r-j).toNat=r by omega] at e

theorem downstream (x : Row) (j : Int) (n i m : Nat) :
    let y := run x (tick n i)
    let r := site j n i
    run (put y r (!y r)) m (site j (n+m) i)=(!lane x j (n+m) i) := by
  dsimp only
  have h := run_right (put (run x (tick n i)) (site j n i)
      (!run x (tick n i) (site j n i))) (run x (tick n i)) (site j n i) m
    (fun a b _=> by rw [put,if_neg (by omega)])
  have a : put (run x (tick n i)) (site j n i)
      (!run x (tick n i) (site j n i)) (site j n i)=(!run x (tick n i) (site j n i)) := by simp [put]
  rw [a,←run_add,show tick n i+m=tick (n+m) i by unfold tick;omega,
    show site j n i+↑m=site j (n+m) i by unfold site tick;omega] at h
  exact (by decide : ∀u v w : Bool,(u ^^ v)=(!w ^^ w) → u=(!v)) _ _ _ h

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Lane
