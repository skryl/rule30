import Rule30.TrackSpoolSpindleDuetBank
import Rule30.TrackSpoolSpindleReelPrior

/-!
Full physical transfer from independent pairs to the eight-rule decoder.
A marker can be changed at the junction of one selected pair while all
other decoder lanes, including padding and phase controls, start intact.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
open Reel (Plan span atLane)
set_option maxHeartbeats 4500000

variable {P : Word} {n k i r : Nat} {D : Plan} {s : Operands} {u : List Operands}

def stamp (k : Nat) := date k+3
def marker (P : Word) (n k : Nat) (D : Plan) (i : Nat) :=
  atLane P n (scale D k) i+28
def trial (P : Word) (n k : Nat) (D : Plan) (i : Nat) (u : List Operands) (d : Bool) :=
  HiddenTile.Cascade.set (frame (bank P n k D u) (stamp k)) (marker P n k D i) d

theorem generated (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s) :
    let y := frame (bank P n k D u) (date k)
    let j := atLane P n (scale D k) i+20
    Two y j s.1 (pulse s.1 s.2 k) ∧
    StripPlan.Ready y j (gate++Reel.codes P i 0 n (D.ops i)) := by
  obtain ⟨g,z⟩ := ready P D h
  rw [commands] at z
  have a := g.ticks z
  rw [show port (initial P n k D i) k=atLane P n (scale D k) i+20 by
    unfold port initial offset;omega] at a
  exact a

theorem fired (P : Word) (n k : Nat) (D : Plan) (u : List Operands) :
    Reel.Bank (frame (bank P n k D u) (elapsed k)) P n D (inputWord k u) (scale D k) := by
  intro i b h
  rw [←mapped,List.getElem?_map] at h
  cases e : (padded n k u)[i]? with
  | none => simp [e] at h
  | some s =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    obtain ⟨g,z⟩ := generated P D e
    have a := g.merge z
    rw [←Ruler.add,show atLane P n (scale D k) i+20-20=atLane P n (scale D k) i by omega] at a
    rw [Reel.Lane,Pass.initial,←h]
    exact a

theorem targeted (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s) (d : Bool) :
    let x := frame (bank P n k D u) (stamp k)
    let y := trial P n k D i u d
    let j := marker P n k D i
    x j=pulse s.1 s.2 k ∧ y j=d ∧ (∀l,l≠j → y l=x l) ∧
    Reel.Lane (frame y 12) (atLane P n (scale D k) i) P i 0 n (nand s.1 d) (D.ops i) := by
  obtain ⟨g,z⟩ := generated P D h
  have a := g.alternate z d
  rw [edit,←Ruler.add,show atLane P n (scale D k) i+20-20=atLane P n (scale D k) i by omega,
    show atLane P n (scale D k) i+20+8=atLane P n (scale D k) i+28 by omega] at a
  dsimp only
  rw [Reel.Lane,Pass.initial]
  exact a

theorem outside (P : Word) (n k : Nat) (D : Plan) (e : i≠r) {q : Int}
    (l : atLane P n (scale D k) r-↑(span P n D.width)≤q)
    (z : q<atLane P n (scale D k) r+8) :
    q+24<marker P n k D i ∨ marker P n k D i<q := by
  unfold marker atLane at *
  have a : span P n D.width+47≤Reel.pitch P n (scale D k) := by
    unfold Reel.pitch span scale
    omega
  have b (u v : Nat) (c : u<v) :
      (Reel.pitch P n (scale D k):Int)*(↑u+1)≤(Reel.pitch P n (scale D k):Int)*↑v :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  by_cases g : i<r
  · have f := b i r g
    rw [Int.mul_add,Int.mul_one] at f
    right;omega
  have f := b r i (by omega)
  rw [Int.mul_add,Int.mul_one] at f
  left;omega

theorem stable (P : Word) (n k : Nat) (D : Plan) (u : List Operands) (d : Bool)
    (e : i≠r) {q : Int}
    (l : atLane P n (scale D k) r-↑(span P n D.width)≤q)
    (z : q<atLane P n (scale D k) r+8) :
    frame (trial P n k D i u d) 12 q=frame (bank P n k D u) (elapsed k) q := by
  rw [trial,show elapsed k=stamp k+12 by unfold elapsed stamp;omega,Ruler.add]
  have a := outside P n k D e l z
  apply light_cone
  intro m w t
  rw [HiddenTile.Cascade.set,if_neg (by omega)]

theorem rest (P : Word) (D : Plan) (d : Bool) (e : i≠r)
    {b : Bool} (h : (Reel.padded (inputWord k u) n)[r]?=some b) :
    Reel.Lane (frame (trial P n k D i u d) 12) (atLane P n (scale D k) r)
      P r 0 n b (D.ops r) := by
  obtain ⟨a,z⟩ := fired P n k D u r b h
  constructor
  · intro m l
    rw [stable P n k D u d e (by omega) (by omega)]
    exact a m l
  intro m l
  have c := l
  rw [Reel.size,D.size] at c
  have t : m<span P n D.width := c
  rw [stable P n k D u d e (by omega) (by omega)]
  exact z m l

/-- Editing the live east operand of a single pair at a generated tick
updates exactly one decoded X input. Every subsequent program is fixed. -/
theorem cause (P : Word) (n k : Nat) (D : Plan) (h : u[i]?=some s) (d : Bool) :
    let x := frame (bank P n k D u) (stamp k)
    let y := trial P n k D i u d
    let j := marker P n k D i
    x j=pulse s.1 s.2 k ∧ y j=d ∧ (∀l,l≠j → y l=x l) ∧
    Reel.Bank (frame y 12) P n D ((inputWord k u).set i (nand s.1 d)) (scale D k) := by
  have l : i<u.length := by
    by_cases p : i<u.length
    · exact p
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  have m : i<(inputWord k u).length := by rw [inputWord,List.length_map];exact l
  obtain ⟨a,b,z,w⟩ := targeted (i:=i) (n:=n) (k:=k) (u:=u) (s:=s) P D
    (by rw [padded,List.getElem?_append_left l,h]) d
  refine ⟨a,b,z,?_⟩
  intro r g f
  rw [Reel.padded,←List.set_append_left i _ m] at f
  by_cases e : i=r
  · subst r
    rw [List.getElem?_set_self (by rw [List.length_append];omega),Option.some.injEq] at f
    rw [←f];exact w
  rw [List.getElem?_set_ne e] at f
  exact rest P D d e f

end Rule30.TrackSpool.Spindle.Duet
