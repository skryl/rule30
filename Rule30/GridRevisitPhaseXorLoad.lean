import Rule30.GridRevisitPhaseXorFront

/-!
Load every future X before evolution begins. The inverse half-line
depends on the remaining operands only. The incoming state is absent
from the installer for that half-line. Both branches deliver exactly
the same next X on the same clock and at the same location.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Xor
open HiddenFollow.Phase
open HiddenTile.Restart (under)
open HiddenTile.Cascade (change_bit)
open Ruler (frame)

def port (D n : Nat) := Dock.port D+1094+612*↑n
def layout (j : Int) (d x : Bool) (w : Row) : Row := fun i =>
  if i<j then w i else (patch (middle d) x).testBit (i-j).toNat
def terminal (D : Nat) :=
  under (Dock.tone 1288) (Dock.port D) 5836 (Dock.terminal D)
def stage (j : Int) := place (fun _ => false) j 1197 [true,true]

def west (D : Nat) : List Bool → Row
  | [] => place (terminal D) (port D 0) 1197 (Fold.program true [])
  | x::u => fun i =>
    let j := port D (u.length+1)
    if i<j-1553 then
      under tone (j+223) 1776 (layout (port D u.length) false x (west D u)) i
    else stage j i

def model (D : Nat) (d x : Bool) (u : List Bool) :=
  layout (port D u.length) d x (west D u)
def Loaded (z : Row) (D : Nat) (d x : Bool) (u : List Bool) :=
  Front z (port D u.length) d x ∧ ∀ i,i<port D u.length → z i=west D u i

variable {z w : Row} {j : Int} {D : Nat} {d x y : Bool} {u : List Bool}

theorem loaded (D : Nat) (d x : Bool) (u : List Bool) : Loaded (model D d x u) D d x u := by
  constructor
  · intro i l
    rw [model,layout,if_neg (by omega),show (port D u.length+↑i-port D u.length).toNat=i by omega]
  intro i l
  rw [model,layout,if_pos l]

theorem Loaded.write (h : Loaded z D d x u) (b : Bool) :
    Loaded (HiddenTile.Relay.put z (port D u.length+834) b) D d b u := by
  constructor
  · intro i l
    rw [HiddenTile.Relay.put,h.1 i l,patch,patch,change_bit,change_bit]
    by_cases q : i=834
    · rw [if_pos q,if_pos (by omega),if_pos q]
    rw [if_neg q,if_neg q,if_neg (by omega)]
  intro i l
  rw [HiddenTile.Relay.put,if_neg (by omega),h.2 i l]

theorem agree (h : ∀i,j≤i → z i=w i) (t : Nat) :
    ∀i,j≤i → frame z t i=frame w t i := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact h
  | succ t ih =>
    intro i l
    rw [HiddenTile.advance,HiddenTile.advance,ih _ l,ih _ (by omega),ih _ (by omega)]

theorem Front.staged (h : Front z j d x) (r : ∀i,j-1553≤i → i<j → z i=stage j i) :
    (∀ i : Nat,835≤i → i<width →
      frame z 1776 (j-2388+↑i)=(patch (middle (d ^^ x)) false).testBit i) ∧
    ∀ k<1776, HiddenTile.Strip (frame z k) (j-1553) 2 (tone k) := by
  let v : Row := fun i => if i<j then stage j i else z i
  have s : Cold v j 1197 [true,true] := by
    apply (cold (fun _ => false) j 1197 [true,true]).congr
    intro i l
    simp only [v,stage,if_pos l]
  have f : Front v j d x := by
    intro i l
    simp only [v,if_neg (show ¬j+↑i<j by omega)]
    exact h i l
  have e : ∀i,j-1553≤i → z i=v i := by
    intro i l
    dsimp only [v]
    split
    · exact r i l (by assumption)
    rfl
  have a := f.complete s
  constructor
  · intro i l m
    rw [agree e _ _ (by omega)]
    exact a.1 i m
  intro k l i m
  rw [agree e _ _ (by omega)]
  exact a.2 k l i m

set_option exponentiation.threshold 1000 in
private theorem shared (d y : Bool) (i : Nat) (h : i<835) :
    (patch (middle d) y).testBit i=(patch (middle false) y).testBit i := by
  rw [patch,patch,change_bit,change_bit]
  have t := congrArg (fun b : Nat => b.testBit i) same
  dsimp only at t
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Bool.true_and] at t
  cases d
  · rfl
  rw [t]

theorem Loaded.next (h : Loaded z D d x (y::u)) :
    Loaded (run z 1776) D (d ^^ x) y u := by
  let j := port D (u.length+1)
  let k := port D u.length
  have p : k=j-612 := by unfold k j port;omega
  have r : ∀i,j-1553≤i → i<j → z i=stage j i := by
    intro i l m
    rw [h.2 i m,west]
    dsimp only
    rw [if_neg (by omega)]
  obtain ⟨g,b⟩ := h.1.staged r
  have lo : ∀i,i<j+223-↑(1776:Nat) →
      run z 0 i=under tone (j+223) 1776 (model D false y u) i := by
    intro i l
    rw [run,h.2 i (by change i<j;omega),west]
    dsimp only
    rw [if_pos (by change i<j-1553;omega)]
    rfl
  have a := HiddenTile.Restart.realized lo (by
    intro t l
    rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,show j+223-↑(1776:Nat)=j-1553 by omega]
    exact b _ l)
  rw [Nat.zero_add] at a
  constructor
  · intro i l
    change run z 1776 (k+↑i)=_
    by_cases bound : i<835
    · rw [a _ (by omega)]
      exact ((loaded D false y u).1 i l).trans (shared _ _ _ bound).symm
    have e := g i (by omega) l
    rw [frame,show port D (y::u).length-2388+↑i+↑(1776:Nat)=k+↑i by
      change j-2388+↑i+↑(1776:Nat)=k+↑i;omega] at e
    rw [e,patch,patch,change_bit,change_bit,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [a _ (by change i<k at l;omega)]
  exact (loaded D false y u).2 i l

end Rule30.Grid.Revisit.PhaseCounter.Xor
