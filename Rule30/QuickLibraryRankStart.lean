import Rule30.QuickLibraryRankEdit

/-!
A short, directly replayable entrance to the comparison. The two
inputs are literal cells on rays 3 and 2, with a copy of the second
at 1. Every lower ray is arbitrary. The same upper controller returns
with both inputs complemented every 1,152 ticks.
-/
namespace Rule30.Quick.Seven.Library.Rank.Start
open Braid Seal Courier Packet Rule30.Plan.Packed

def base := Courier.seed 5 true true true

def initial (c d : Bool) (tail : Row) : Row := fun i =>
  if i>3 then base i else if i=3 then c else if i>0 then d else tail i

def Ready (x : Row) (c d : Bool) := Upper 0 x (initial c d plate)

theorem aligned : Seal.phase 0 5=64 := by decide +kernel

theorem load (c d : Bool) (tail : Row) : Ready (initial c d tail) c d := by
  intro i hi
  simp [initial,hi]

theorem original : Ready base false false := by
  intro i hi
  by_cases h : i>3
  · simp [initial,h]
  rcases show i=1 ∨ i=2 ∨ i=3 by omega with e|e|e <;> subst i <;> decide +kernel

variable {x : Row} {c d : Bool}

theorem Ready.high (g : Ready x c d) : Upper 3 x base := by
  intro i hi
  rw [g _ (by omega),initial,if_pos hi]

theorem Ready.above (g : Ready x c d) : Upper 14 x plate := by
  intro i hi
  rw [g.high _ (by omega),base,(Courier.patch aligned true true true).high i hi]

theorem Ready.input (g : Ready x c d) : x 3=c ∧ x 2=d ∧ x 1=d := by
  rw [g _ (by decide : (3:Int)>0),g _ (by decide : (2:Int)>0),g _ (by decide : (1:Int)>0)]
  simp [initial]

def head (c d : Bool) := 0x30f0 + 4*c.toNat + 3*d.toNat

private def rail := 14*((2^2304-1)/511)

def window (c d : Bool) := join 1 14 (head c d) rail

private theorem low (c d : Bool) (i : Fin 14) :
    (head c d).testBit i.val=initial c d plate (1+↑i.val) := by decide +revert +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
private theorem top (i : Fin 2304) :
    rail.testBit i.val=plate (15+↑i.val) := by decide +revert +kernel

theorem Ready.filled (g : Ready x c d) : Has x 1 2318 (window c d) := by
  have a : Has x 1 14 (head c d) := by
    intro i hi
    rw [g _ (by omega)]
    exact low c d ⟨i,hi⟩
  refine a.append (m:=2304) ?_
  intro i hi
  rw [g.above _ (by omega)]
  exact top ⟨i,hi⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem back (c d : Bool) :
    Packet.evolve (window c d) 1152 % 2^14=head (!c) (!d) := by
  decide +revert +kernel

theorem Ready.again (g : Ready x c d) : Ready (moving x 1152) (!c) (!d) := by
  intro i hi
  by_cases f : 14<i
  · have b := Seal.above g.above 1152 i f
    rw [diagram,show 1152=72*16+0 by decide,Seal.period] at b
    rw [b,initial,if_pos (by omega),base,(Courier.patch aligned true true true).high i f]
    rfl
  let k := (i-1).toNat
  have le : k<14 := by unfold k; omega
  have e : (head (!c) (!d)).testBit k=initial (!c) (!d) plate (1+↑k) :=
    low _ _ ⟨k,le⟩
  rw [←back,Nat.testBit_mod_two_pow,decide_eq_true le,Bool.true_and,
    g.filled.after (m:=14) 1152 (by decide) _ le,show 1+↑k=i by unfold k; omega,
    show (1:Int)+↑(1152:Nat)+↑k=i+↑(1152:Nat) by unfold k; omega] at e
  exact e

theorem Ready.view (g : Ready x c d) (t : Nat) (le : t≤1152) :
    grab (window c d) t=data x 4 t := by
  have a := g.filled.after (m:=4) t (by omega)
  unfold grab data atDate Seal.read
  dsimp only
  rw [a 3 (by decide),a 2 (by decide),a 1 (by decide),a 0 (by decide)]
  simp only [moving]
  rw [show (1:Int)+↑t+↑(3:Nat)=4+↑t by omega,show (1:Int)+↑t+↑(2:Nat)=4-1+↑t by omega,
    show (1:Int)+↑t+↑(1:Nat)=4-2+↑t by omega,show (1:Int)+↑t+↑(0:Nat)=4-3+↑t by omega]

end Rule30.Quick.Seven.Library.Rank.Start
