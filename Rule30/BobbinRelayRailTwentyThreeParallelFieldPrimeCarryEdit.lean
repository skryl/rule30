import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
The generated site controls a complete 12-trit pulse. Compare the untouched
trajectory to a one-cell intervention nine ticks into the same first tile.
The intervention is a causality check and is absent from the natural run.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

def symbol (v : Row) (z : Int) : Carry := trit (v z) (v (z+1))

/-- A whole pulse at one advancing ray, using only physical cells. -/
def Pulse (v : Nat → Row) (t : Nat) (z : Int) : Prop :=
  ∀d : Fin 12, symbol (v (t+d.val)) (z-12+↑d.val)=(history.reverse)[d.val]'(by
    change d.val<12;omega)

theorem front (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) (d : Fin 9) :
    symbol (Rule30.run (RingScan.row x) (useTick i j+d.val)) (site n i j-12+↑d.val)=
      (history.reverse)[d.val]'(by change d.val<12;omega) := by
  have p := cell (r:=13) (t:=d.val) hn h j (by omega) (by decide)
  have q := cell (r:=12) (t:=d.val) hn h j (by omega) (by decide)
  rw [show site n i j+1+↑d.val-↑(13:Nat)=site n i j-12+↑d.val by omega] at p
  rw [show site n i j+1+↑d.val-↑(12:Nat)=site n i j-12+↑d.val+1 by omega] at q
  unfold symbol
  rw [p,q]
  exact prefixNine _ d

theorem lastThree {v : Row} {z : Int} (h : Pattern v z b) :
    symbol v (z-3)=hot ∧ symbol (Rule30.step v) (z-2)=hot ∧
    symbol (Rule30.step (Rule30.step v)) (z-1)=(if b then cold else warm) := by
  obtain ⟨a,d,e,f,g⟩ := h
  have x₁ : Rule30.step v (z-2)=true := by
    simp [Rule30.step,Rule30.localRule,show z-2-1=z-3 by omega,show z-2+1=z-1 by omega,a,d,e]
  have x₂ : Rule30.step v (z-1)=b := by
    simp [Rule30.step,Rule30.localRule,show z-1-1=z-2 by omega,d,e,f]
  have x₃ : Rule30.step v z=true := by
    simp [Rule30.step,Rule30.localRule,e,f,g]
  have y₁ : Rule30.step (Rule30.step v) (z-1)=false := by
    rw [Rule30.step,show z-1-1=z-2 by omega,show z-1+1=z by omega,x₁,x₂,x₃]
    cases b <;> rfl
  have y₂ : Rule30.step (Rule30.step v) z=(!b) := by
    rw [Rule30.step,x₂,x₃]
    cases b <;> rfl
  unfold symbol
  rw [a,x₁,show z-1+1=z by omega,y₁,y₂]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

def setBit (v : Row) (z : Int) (b : Bool) : Row :=
  fun p => if p=z then b else v p

def changed (v : Nat → Row) (t : Nat) (z : Int) (u : Bool) : Nat → Row :=
  fun s => if s<t then v s else Rule30.run (setBit (v t) z u) (s-t)

theorem reset {v : Row} {z : Int} (h : Pattern v z b) (u : Bool) :
    Pattern (setBit v z u) z u := by
  obtain ⟨a,d,e,_,g⟩ := h
  simp [Pattern,setBit,show z-3≠z by omega,show z-2≠z by omega,show z-1≠z by omega,
    show z+1≠z by omega,a,d,e,g]

theorem controlled (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) (u : Bool) :
    let v := Rule30.run (RingScan.row x)
    let T := useTick i j
    let z := site n i j
    Pulse (changed v (T+9) z u) T z ↔ u=true := by
  intro v T z
  have d := lastThree (reset (inputs hn h j) u)
  let w := changed v (T+9) z u
  have active (k : Nat) : w (T+9+k)=Rule30.run (setBit (v (T+9)) z u) k := by
    unfold w changed
    rw [if_neg (by omega : ¬T+9+k<T+9),show T+9+k-(T+9)=k by omega]
  have a : symbol (w (T+9)) (z-12+↑(9:Nat))=hot := by
    rw [show z-12+↑(9:Nat)=z-3 by omega,active 0]
    exact d.1
  have c : symbol (w (T+10)) (z-12+↑(10:Nat))=hot := by
    rw [show z-12+↑(10:Nat)=z-2 by omega,active 1]
    exact d.2.1
  have e : symbol (w (T+11)) (z-12+↑(11:Nat))=(if u then cold else warm) := by
    rw [show z-12+↑(11:Nat)=z-1 by omega,active 2]
    exact d.2.2
  constructor
  · intro p
    have l : symbol (w (T+11)) (z-12+↑(11:Nat))=cold := p 11
    rw [e] at l
    cases u <;> simp_all
  intro on k
  by_cases low : k.val<9
  · have v' : T+k.val<T+9 := by omega
    simp only [changed,if_pos v']
    exact front hn h j ⟨k.val,low⟩
  have : k=9 ∨ k=10 ∨ k=11 := by omega
  rcases this with rfl|rfl|rfl
  · exact a
  · exact c
  · rw [on,if_pos rfl] at e
    exact e

theorem unedited (x : Row) (t : Nat) (z : Int) :
    changed (Rule30.run x) t z (Rule30.run x t z)=Rule30.run x := by
  have q : setBit (Rule30.run x t) z (Rule30.run x t z)=Rule30.run x t := by
    funext p
    simp only [setBit]
    split <;> simp_all
  funext p
  unfold changed
  split
  · rfl
  rw [q,←Rule30.run_add,show t+(p-t)=p by omega]

theorem acts (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) :
    let v := Rule30.run (RingScan.row x)
    let T := useTick i j
    let z := site n i j
    v (T+9) z=parity (i/6) ∧
    (Pulse v T z ↔ parity (i/6)=true) ∧
    (Pulse (changed v (T+9) z (!v (T+9) z)) T z ↔ ¬Pulse v T z) := by
  intro v T z
  have key : v (T+9) z=parity (i/6) := (inputs hn h j).2.2.2.1
  have orig := controlled hn h j (v (T+9) z)
  change Pulse (changed v (T+9) z (v (T+9) z)) T z ↔ _ at orig
  have e : changed v (T+9) z (v (T+9) z)=v := unedited _ _ _
  rw [e] at orig
  refine ⟨key,orig.trans (by rw [key]),?_⟩
  exact (controlled hn h j _).trans (by rw [orig];simp)

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
