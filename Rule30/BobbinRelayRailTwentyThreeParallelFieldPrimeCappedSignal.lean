import Rule30.BobbinLogicTailPrimeRotorCap

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A physical threshold receiver for any population of five-pulse packets.
When q exceeds the threshold, the cut is driven by an exactly known
pair of rays all the way to the deadline.
-/

namespace Field.Pair.Prime.Capped
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rotor
open Rotor.Cap (detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

variable {α : Type} {x y s : Tape} {n b q e t : Nat}

structure Ready (x : Tape) (n q b : Nat) : Prop where
  large : 2≤n
  loaded : Running x n (5*q) false
  stock : drop x n=entrance
  inside : q≤b

def clock (q : Nat) := Terminal.date q-2
def stop (e : Nat) := 65470+672*e
def jumps (e : Nat) := 331+3*e
def cut (n e : Nat) := n+27524+224*jumps e
def station (x : Tape) (n b : Nat) :=
  HiddenTile.Fir.view (Terminal.board x n b 2) (-10984)

theorem byStop (q e : Nat) : clock q≤stop e ↔ q≤4*e+8 := by
  unfold clock Terminal.date stop
  omega

theorem first (h : Ready x n q b) (t : Nat) :
    Terminal.First (Terminal.board x n b 2) t ↔ t=clock q := by
  rw [Terminal.first h.large h.loaded h.stock h.inside (by unfold Terminal.date;omega)]
  unfold clock Terminal.date
  omega

theorem pair (h : Ready x n q b) (e t : Nat) (l : 4*e+8<q) :
    Rule30.run (station x n b) t (↑t-↑(stop e))=
      steps x (2+t) (cut n e+68) ∧
    Rule30.run (station x n b) t (↑t-↑(stop e)+1)=
      steps x (2+t) (cut n e+67) := by
  rw [station,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view]
  have r := h.inside
  constructor
  · exact Terminal.tap _ _ _ _ _ _ (by unfold cut Terminal.extent jumps;omega)
      (by unfold stop Terminal.origin cut jumps;omega)
  · exact Terminal.tap _ _ _ _ _ _ (by unfold cut Terminal.extent jumps;omega)
      (by unfold stop Terminal.origin cut jumps;omega)

private theorem boot (h : Ready x n q b) (e : Nat) (l : t≤17268) (j : Nat) :
    steps x t (cut n e+j)=Cap.level t j := by
  have p : drop x (n+18844)=Rotor.stock := by
    rw [Rec.split,h.stock,Rule30.Selector.Weighted.Receiver.tail]
  rw [show cut n e+j=(n+18844)+(14*(620+16*jumps e)+j)
      by unfold cut;omega,Cap.early p (by unfold jumps;omega)]
  unfold Cap.level
  rw [show (14*(620+16*jumps e)+j)%14=j%14 by omega]

theorem follows (h : Ready x n q b) (r : 4*e+8<q) (l : t≤stop e) :
    Rule30.run (station x n b) t (↑t-↑(stop e))=(Cap.drive t).testBit 0 ∧
    Rule30.run (station x n b) t (↑t-↑(stop e)+1)=(Cap.drive t).testBit 1 := by
  rw [(pair h e t r).1,(pair h e t r).2,(Cap.code t).1,(Cap.code t).2]
  by_cases a : 2+t≤17268
  · exact ⟨boot h _ a _,boot h _ a _⟩
  obtain ⟨j,d⟩ := Nat.exists_eq_add_of_le (show 17268≤2+t by omega)
  have p := (Rotor.feed h.large h.loaded h.stock).laps (jumps e)
  have z := Cap.after (t:=j) p.pulses p.field (by unfold jumps;unfold stop at l;omega)
  rw [←steps_add,←d,←cut] at z
  unfold Cap.level at z ⊢
  rw [show (2+t)%12=j%12 by omega]
  exact z

theorem high (h : Ready x n q b) (r : 4*e+8<q) :
    Rule30.run (station x n b) (stop e) 0=true := by
  have p := (follows h r (Nat.le_refl _)).1
  rw [Int.sub_self,(Cap.code _).1,Cap.level,
      show (2+stop e)%12=0 by unfold stop;omega] at p
  exact p

theorem word (x : Tape) (n b t : Nat) :
    detector.fires (Rule30.run (station x n b) t) ↔
      bell.fires (Rule30.run (Terminal.board x n b 2) t) := by
  rw [station,HiddenTile.Fir.view_run]
  constructor
  · intro h j
    have r : HiddenTile.Fir.view (Rule30.run (Terminal.board x n b 2) t) (-10984)
        (0+↑j.val)=bell.pattern.get j := h j
    rw [Int.zero_add,HiddenTile.Fir.view] at r
    exact r
  intro h j
  change HiddenTile.Fir.view (Rule30.run (Terminal.board x n b 2) t) (-10984)
      (0+↑j.val)=bell.pattern.get j
  rw [Int.zero_add,HiddenTile.Fir.view]
  exact h j

end Field.Pair.Prime.Capped

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
