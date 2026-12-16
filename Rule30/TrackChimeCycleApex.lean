import Rule30.TrackChimeCycle
import Rule30.TrackChimeCourierSink

/-! One stationary recurring program actually generates moving-clock
witnesses for every sufficiently long period and every eastern suffix. -/
namespace Rule30.TrackChime.Cycle
open TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready span code)
open Courier.Sink (program state)
set_option Elab.async false
set_option maxHeartbeats 1400000

def site (b : Bool) (n : Nat) :=
  if b then (if n%4<2 then 4 else 1) else (if n%5<3 then 1 else 0)

def install (b : Bool) (east : Row) : Row := fun i =>
  if i<0 then Stream.tape program 0 i else if i<38 then
    (code (Gate.branch b)).testBit i.toNat else east (i-38)

def Station (x : Row) (b : Bool) := Ready x (Stream.tape program 0) (Gate.branch b)

variable {x : Row} {b : Bool}

theorem ready (b : Bool) (east : Row) : Station (install b east) b := by
  constructor
  · intro i h
    rw [install,if_pos h]
  intro k h
  have l : span (Gate.branch b)≤38 := by decide +revert +kernel
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem east (b : Bool) (y : Row) (i : Int) (l : 38≤i) :
    install b y i=y (i-38) := by rw [install,if_neg (by omega),if_neg (by omega)]

theorem repeats (n : Nat) : Echo.Repeats program n := fun _ => rfl

theorem visit (g : Station x b) (n : Nat) :
    Ready (run x (17036*n)) (Stream.tape program 0) (state b n) := by
  have a := (repeats n).ready g
  rw [(Courier.Sink.clock b n).1,(Courier.Sink.clock b n).2] at a
  exact a

theorem changes (b : Bool) (n : Nat) :
    site b n<5 ∧ 5≤span (state b n) ∧ 5≤span (state b (n+1)) ∧
      (code (state b n)).testBit (site b n) ≠ (code (state b (n+1))).testBit (site b n) := by
  have z : ∀v : Bool,∀m : Fin 20,site v m.val<5 ∧ 5≤span (state v m.val) ∧
      5≤span (state v (m.val+1)) ∧ (code (state v m.val)).testBit (site v m.val) ≠
        (code (state v (m.val+1))).testBit (site v m.val) := by decide +kernel
  have a := z b ⟨n%20,by omega⟩
  dsimp only at a
  unfold state site at a ⊢
  rwa [show n%20%4=n%4 by omega,show (n%20+1)%4=(n+1)%4 by omega,
    show n%20%5=n%5 by omega,show (n%20+1)%5=(n+1)%5 by omega] at a

theorem active (g : Station x b) : Active x 17036 := by
  refine ⟨by decide,?_,?_⟩
  · intro i h
    exact ((visit g 1).base i h).trans (g.base i h).symm
  intro n
  obtain ⟨a,c,d,e⟩ := changes b n
  refine ⟨↑(site b n),by omega,by omega,?_⟩
  have u := (visit g n).word (site b n) (by omega)
  have w := (visit g (n+1)).word (site b n) (by omega)
  rw [Int.zero_add] at u
  rw [Int.zero_add,Nat.mul_succ] at w
  rw [←u,←w]
  exact e

end Rule30.TrackChime.Cycle
