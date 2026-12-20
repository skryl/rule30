import Rule30.GridRevisitPhasePairGate

/-!
An ordinary finite row with two adjacent raw inputs. The identical
receiver and remaining program are used for all four settings. An
arbitrary finite list of OR instructions follows the implication gate.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Pair
open HiddenFollow.Phase
open HiddenTile.Register (detector)
open Bridge (Arrival)
open Fold (code result program accepts spanN suffix duration_append)
open Ruler (frame)

def deadline (n : Nat) := 5834+3314*n
def phase (n : Nat) := 1290+52*n
def port (n : Nat) := Dock.seam (deadline n)+↑(spanN n)
def date (n : Nat) := Dock.date (deadline n)
def board (n : Nat) : Row := fun i =>
  if i<port n then Dock.receiver (phase n) (deadline n) i
  else (middle false).testBit (i-port n).toNat
def row (x y f : Bool) (u : List Bool) :=
  assign (place (board u.length) (port u.length) 1199 (program f u)) (port u.length) x y
def limit (n : Nat) := HiddenTile.Restart.base
  (HiddenTile.Turn.extent (Dock.size (deadline n)) 78)-4*↑(deadline n)

variable {z : Row} {j : Int} {x y : Bool}

theorem Ready.arrival (f : Bool) (u w : List Bool)
    (h : Ready z j x y (code u++suffix f w)) :
    let bs := true::(code u++suffix f w)
    Arrival z (j-↑(HiddenFollow.Phase.distance bs)) (1199+13*bs.length) .low
      (1121+Fold.duration u+4713+Fold.extra w+34*(!(accepts (gate x y) f u)).toNat) := by
  have e := h.depart.go h.2
  have a := (by decide +kernel : ∀x y, (target x y).next true=Tap.out (gate x y) ∧
    duration x y+(target x y).cost true=1121+Tap.delay (gate x y)) x y
  obtain ⟨r,b⟩ := Fold.cost (gate x y) f u w
  rw [finish,elapsed,a.1,r,←Nat.add_assoc,a.2,Nat.add_assoc,b] at e
  rw [show 1121+(Fold.duration u+4713+Fold.extra w+34*(!(accepts (gate x y) f u)).toNat)=
    1121+Fold.duration u+4713+Fold.extra w+34*(!(accepts (gate x y) f u)).toNat by omega] at e
  exact e

variable (x y f : Bool) (u : List Bool)

theorem loaded : Ready (row x y f u) (port u.length) x y (code u++suffix f u) := by
  let j := port u.length
  let r := place (board u.length) j 1199 (program f u)
  have b : Ready r j true false (code u++suffix f u) := by
    refine ⟨⟨false,fun i _ => ?_⟩,cold _ _ _ _⟩
    rw [show r=place (board u.length) j 1199 (program f u) by rfl,
      untouched _ _ _ _ _ (.inr (by omega)),board,if_neg (by unfold j;omega),
      show (j+↑i-port u.length).toNat=i by unfold j;omega]
    have e := entry false
    rw [before,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [patch,HiddenTile.Cascade.change_bit,HiddenTile.Cascade.change_bit]
    split
    · subst i;exact e.2.2
    split
    · subst i;exact e.2.1
    rfl
  exact b.write x y

theorem independent (a b : Bool) (i : Int)
    (ha : i≠port u.length+830) (hb : i≠port u.length+831) :
    row x y f u i=row a b f u i := by
  simp only [row,assign,HiddenTile.Relay.put,if_neg ha,if_neg hb]

theorem west (i : Int) (h : i<Dock.seam (deadline u.length)) :
    row x y f u i=Dock.receiver (phase u.length) (deadline u.length) i := by
  have v := (Fold.shape f u).1
  have g : i<port u.length := by unfold port;omega
  rw [row,assign,HiddenTile.Relay.put,HiddenTile.Relay.put,if_neg (by omega),
    if_neg (by omega),untouched _ _ _ _ _ (.inl (by unfold port;omega)),board,if_pos g]

set_option exponentiation.threshold 1000 in
theorem exterior : HiddenTile.Restart.Past (row x y f u) (limit u.length) ∧
    ∀i,port u.length+890≤i → row x y f u i=false := by
  constructor
  · intro i hi
    have q : i<Dock.seam (deadline u.length) := by
      unfold limit HiddenTile.Restart.base at hi
      unfold Dock.seam Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port HiddenTile.Buffer.center
      omega
    rw [west _ _ _ _ _ q]
    exact Dock.finite _ _ i hi
  intro i l
  rw [row,assign,HiddenTile.Relay.put,HiddenTile.Relay.put,if_neg (by omega),
    if_neg (by omega),untouched _ _ _ _ _ (.inr (by omega)),board,if_neg (by omega)]
  have d : middle false%2^890=middle false := Nat.mod_eq_of_lt (by decide +kernel)
  rw [←d,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

theorem fires (s : Nat) :
    detector.fires (run (row x y f u) s) ↔
      s=date u.length ∧ accepts (gate x y) f u=true := by
  have g := (loaded x y f u).arrival f u u
  have p : Arrival (row x y f u) (Dock.seam (deadline u.length)) (phase u.length) .low
      (deadline u.length+34*(!(accepts (gate x y) f u)).toNat) := by
    obtain ⟨l,b⟩ := Fold.shape f u
    rw [program] at l b
    dsimp only at g
    rw [l,b,port,Int.add_sub_cancel,show 1199+13*(7+4*u.length)=phase u.length by
      unfold phase;omega,show 1121+Fold.duration u+4713+Fold.extra u=deadline u.length by
        have := (Fold.lengths u).2.2.2;unfold deadline;omega] at g
    exact g
  rw [Dock.detect (west x y f u) p.1 p.2.1 (by omega)
    (by unfold phase deadline;omega)]
  unfold date
  cases accepts (gate x y) f u <;> simp

theorem signal :
    detector.eventually (row x y f u) ↔ accepts (gate x y) f u=true := by
  constructor
  · rintro ⟨t,h⟩;exact ((fires _ _ _ _ t).mp h).2
  exact fun h => ⟨_,(fires _ _ _ _ _).mpr ⟨rfl,h⟩⟩

theorem implication : detector.eventually (row x y true []) ↔ (x=true → y=true) := by
  rw [signal]
  cases x <;> cases y <;> decide

end Rule30.Grid.Revisit.PhaseCounter.Pair
