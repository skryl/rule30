import Rule30.DoubleRelayReelStock

/-!
The 21-tick catch can repeat autonomously. The extra six fixed cells
of the register are counted as part of the control word only in the
proof of independence from the live bit and the eastern continuation.
-/
namespace Rule30.DoubleRelay.Reel.Catch
open Packet Routing Routing.Op Diagonal.Packets.Spatial
open Plan.Packed (join)
set_option Elab.async false

def command (s : Bool) : Op := ⟨ticks s,35,join 1 29 (code s) 9,18⟩
def make (s : Bool) (y : Row) : Row := fun i => (command s).load y (i-6)

variable {x y : Row} {a g s f : Bool} {n : Nat}

set_option maxHeartbeats 10000000 in
theorem safe (s : Bool) : (command s).Safe :=
  by cases s <;> constructor <;> decide +kernel

theorem keep (s : Bool) (p : Pins x n y) : Pins (make s x) (29+n) (make s y) := by
  intro j lo hi
  exact preserve (safe s) p (j-6) (by change -(↑(35+n):Int)≤j-6;omega) (by omega)

private theorem firstSix (q : lane a g x) : Has x 0 6 9 := by
  have e (a g : Bool) : agree 6 (data a g) 9=true := by decide +revert +kernel
  exact Has.replace q (by decide : 6≤8) (e _ _)

theorem instruction (s : Bool) (y : Row) :
    clip s (make s y) ∧ Has (make s y) 0 6 9 := by
  have e := (Routing.Op.ready (safe s) y).1
  change Has ((command s).load y) (-35) (29+6) (join 1 29 (code s) 9) at e
  have h := Has.split e
  constructor
  · intro i hi
    rw [h.1 i hi,make]
    congr 1
    omega
  · intro i hi
    rw [h.2 i hi,make]
    congr 1
    omega

theorem admissible (p : LeftEq x (make s y)) : clip s x := by
  intro i hi
  rw [p _ (by omega)]
  exact (instruction _ _).1 _ hi

theorem continuation (p : LeftEq x (make s y)) (q : lane a g x) :
    LeftEq (turn s false x) y := by
  have l : LeftEq (fun i => x (i-(-6))) ((command s).load y) := by
    intro i hi
    dsimp only
    have e : x (i-(-6))=make s y (i-(-6)) := by
      by_cases h : i-(-6)<0
      · exact p _ h
      exact common (firstSix q) (instruction _ _).2 _ (by omega) (by omega)
    rw [e,make,show i-(-6)-6=i by omega]
  intro i hi
  have e := (readied (safe s) l).2 i hi
  rw [Routing.Op.turn,Recurrent.translate] at e
  rw [turn,normal,site]
  change run x (ticks s) (i+ticks s-35-(-6))=y i at e
  rwa [show i+ticks s-35-(-6)=i+(-29+ticks s) by omega] at e

/-- A finite prefix of arbitrary later operations can be placed behind either catch. -/
theorem send (p : LeftEq x (make s y)) (q : lane a g x) (u : (a || g)=true) (f : Bool) :
    LeftEq (turn s f x) y ∧
    lane (next s (branch a f)) (s || branch a f) (turn s f x) := by
  have h := admissible p
  have b := caught h q u f
  rw [touched h q] at b
  exact ⟨(protectedSide h q u f).trans (continuation p q),b⟩

def stock : Stock := ⟨29,by decide,make true,keep true⟩
def seed (a : Bool) : Row := fun i =>
  if i<0 then stock.tape i else (data a true).testBit i.toNat

structure Live (x : Row) (a : Bool) : Prop where
  west : LeftEq x stock.tape
  row : lane a true x

theorem start (a : Bool) : Live (seed a) a := by
  refine ⟨fun i h => if_pos h,?_⟩
  intro i hi
  simp [seed]
  rw [if_neg (by omega)]

theorem Live.prepared (h : Live x a) : LeftEq x (make true stock.tape) :=
  h.west.trans stock.fixed

theorem Live.reroute (h : Live x a) (f : Bool) : Live (turn true f x) (a ^^ f) := by
  obtain ⟨z,t⟩ := send h.prepared h.row (by simp) f
  have e (a f : Bool) : next true (branch a f)=(a ^^ f) := by decide +revert +kernel
  rw [e] at t
  exact ⟨z,t⟩

theorem step (x : Row) : visit 21 8 x 1=turn true false x := by
  funext j
  rw [visit,turn,normal]
  change run x 21 (j-(8:Int)*1)=run x 21 (j+(-8))
  congr 1

theorem Live.again (h : Live x a) (k : Nat) : Live (visit 21 8 x k) a := by
  induction k with
  | zero => rwa [visit_zero]
  | succ k ih =>
    rw [visit_add,step]
    simpa using ih.reroute false

theorem Live.report (h : Live x a) (k : Nat) :
    run x (21*k) (6-8*(k:Int))=a ∧
    run x (21*k+11) (-1-8*(k:Int))=(!a) ∧
    run x (21*k+15) (-1-8*(k:Int))=(!a) := by
  have v := h.again k
  have p := admissible v.prepared
  have w := seen p v.row
  have l := exposed p v.row (by simp) false
  have z : run (visit 21 8 x k) 15 (-1)=(!a) := by
    rw [show 15=11+4 from rfl,run_add]
    exact l.trans w
  rw [view] at w z
  exact ⟨v.row.high,w,z⟩

/-- A single reversal of the emitted bit at an arbitrary visit inverts all
future high pins and reports. The rule evolves normally from that point. -/
theorem Live.edit (h : Live x a) (k m : Nat) :
    let y := split true (visit 21 8 x k)
    run y (10+21*m) (-2-8*(m:Int))=(!a) ∧
    run y (10+21*m+11) (-9-8*(m:Int))=a ∧
    run y (10+21*m+15) (-9-8*(m:Int))=a := by
  have z := ((h.again k).reroute true).report m
  unfold turn at z
  have e (j : Int) (t : Nat) :
      run (fun i => endRow true true (visit 21 8 x k) (i+site true)) t j=
      run (split true (visit 21 8 x k)) (10+t) (j-8) := by
    change run (fun i => run _ 10 (i-8)) t j=_
    rw [Recurrent.translate,run_add]
  rw [e,e,e,show 6-8*(m:Int)-8= -2-8*m by omega,
    show -1-8*(m:Int)-8= -9-8*m by omega] at z
  simpa [Nat.add_assoc] using z

theorem periodic (a : Bool) : Repeats (seed a) (-30) (2^42) := by
  have h := start a
  apply Stock.period stock (t:=21) (by decide) h.west
  intro i hi
  have e := (h.again 1).west i hi
  change run _ 21 (i+(21:Int)-29)=_
  change run _ 21 (i-(8:Int)*1)=_ at e
  rwa [show i+(21:Int)-29=i-8*1 by omega]

end Rule30.DoubleRelay.Reel.Catch
