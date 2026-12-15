import Rule30.CompassQueueFlareNorSource
import Rule30.CompassQueueFlarePortPin
import Rule30.CompassQueueFlareLoad

/-! A moving Queue with an unmodified tap-four suffix. The header
stores the five raw appendant bits. Every one at phase zero pops
in two physical ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open Fast (Clock Top raw)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open CTS (next)

def upper (w : Word) := Ray.walk 0x5668 (2*(launch 0 w%32))
def fuel (w : Word) := 2^18*upper w+0x16c78
def board (n : Nat) (w : Word) := Rounds.install n (fuel w)

theorem cropped (w : Word) : upper w=upper (w.take 2) := by
  match w with
  | [] => rfl
  | [b] => rfl
  | b::c::w =>
    rw [upper,upper,formula,formula]
    simp [body]
    congr 1 <;> omega

theorem high (n : Nat) (w : Word) : Top (board n w) (site n+18) (upper w) := by
  have h := (Rounds.initial n (fuel w)).higher 18
  rw [show fuel w>>>18=upper w by
    rw [fuel,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (by decide)];omega] at h
  exact h

theorem rest (n : Nat) (w : Word) : Port.Rest (board n w) (site n) := by
  refine ⟨Rounds.base _ _,?_⟩
  rw [board,Rounds.packed (Rounds.initial _ _),fuel]
  omega

private theorem checks (w : Word) :
    let y := upper w
    Ray.walk y 2>>>9=y>>>9 ∧ Ray.walk y 32=y ^^^ 1 ∧
    (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk y 1).testBit (9+1+i.val))=raw program ∧
    y<2^15 := by
  rw [cropped]
  match w with
  | [] => decide +kernel
  | [b] => cases b <;> decide +kernel
  | b::c::w =>
    rw [show (b::c::w).take 2=[b,c] from rfl]
    cases b <;> cases c <;> decide +kernel

theorem returned (n : Nat) (w : Word) :
    ∀ i≥site n+↑(27:Nat),frame (board n w) (2^1) i=board n w i := by
  rw [show site n+↑(27:Nat)=site n+18+↑(9:Nat) by omega]
  exact (high n w).returns (checks w).1

def clock (n : Nat) (w : Word) :=
  Rounds.clock n (fuel w) 1 27 (launch 0 w) (returned n w)

theorem tap (n : Nat) (w : Word) : (clock n w).tap 4=site n+18 :=
  (clock n w).locate (high n w) 4 (checks w).2.1

theorem loaded (n : Nat) (w : Word) : (clock n w).Loaded program := by
  apply Eq.trans _ (checks w).2.2.1
  unfold Clock.table
  congr 1
  funext i
  rw [←(high n w).run 1 (9+1+i.val)]
  change frame _ 1 (site n+↑(27:Nat)+1+↑i.val)=_
  congr 1
  omega

theorem blank (n : Nat) (w : Word) (i : Int) (h : site n+33≤i) : board n w i=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+18+↑k := ⟨(i-(site n+18)).toNat,by omega⟩
  rw [high n w k]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (checks w).2.2.2
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem observed (n : Nat) (w : Word) :
    Halts next target.marked (start w) ↔ ∃ j,(clock n w).RawReport [0,0,4,1] 1 j 0 :=
  (clock n w).rawObserver (p:=target) (loaded ..) (w:=w) rfl

theorem promoted (n : Nat) (w : Word) :
    let c := clock n (true::w)
    (∀ t,c.RawMove [0,0,4,1] (c.row 0) t ↔ t=1) ∧
    c.State (next (start (true::w))) 1 ∧
    c.parse (c.row 1) 3 w=true ∧
    (c.Mark 4 1 (c.row 1) ↔ w.head?=some true) := by
  let c := clock n (true::w)
  have e : c.E+0=launch 0 (true::w) := rfl
  have g (t : Nat) : c.RawMove [0,0,4,1] (c.row 0) t ↔ t=1 := by
    rw [show [0,0,4,1]=Fast.shape program by rfl,c.rawMove (loaded ..) e]
    change t=1+2^limit 3 w*0 ↔ t=1
    simp
  have a : c.State (next (start (true::w))) 1 :=
    ((c.rawTransition (loaded ..) (c.start (w:=true::w) rfl)).2 1 ((g _).mpr rfl)).2
  have s : c.E+1=launch 3 w := pop 0 true _
  refine ⟨g,a,(c.parsed s ..).mpr ⟨rfl,rfl⟩,?_⟩
  rw [←show target.prog.size=4 by rfl,←show target.mark.val=1 by rfl,←c.mark a]
  change (next (start (true::w))).phase=target.mark ∧
    (w++[]).head?=some true ↔ _
  rw [List.append_nil]
  exact ⟨fun v => v.2,fun v => ⟨rfl,v⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
