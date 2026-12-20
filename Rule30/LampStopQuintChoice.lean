import Rule30.LampStopQuintPin

/-!
Before every action three physical sites record a one-hot command.
For two distinct permutation choices one of those sites, at an offset
computed just from the two alternatives, displays the literal selector.
No condition on the incoming state or on the surrounding script is needed.
-/
namespace Rule30.LampStop.Quint
open HiddenTile.Restart (under rewind)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 900000

def port : Act → Int
  | .hold => 23
  | .p => 15
  | .q => 24

variable {x : Row} {j : Int} {s : State} {u v w : List Act} {a : Act}

private theorem card {c w : Word} {y : Row} (m : HiddenTile.Strip y (j-4-13) 14 c.bits)
    (i : Nat) (l : i<14) :
    plant j w y (j-14-↑i)=rewind w.clock 0 10 (Bridge.raw c) i := by
  rw [plant,if_pos (by omega),under,show (j-3-↑(10:Nat)-(j-14-↑i)-1:Int).toNat=i by omega,
      HiddenTile.Birch.sameRewind (u:=fun k : Nat => y (j-3-↑k-1))
    (v:=Bridge.raw c) w.clock 0 10 i (fun k _ => Bridge.matchesRaw (j:=j) m k (by omega))]

private theorem localBit (h : Fits x j (board j (a :: v) s)) (i : Nat) (l : i<14) :
    x (j-14-↑i)=rewind (initial 0).clock 0 10 (Bridge.raw (first a 0)) i := by
  let y := plant (j-8) (second a 0) (face (j-12) (a.apply 0) (stock (j-12) v))
  have m : HiddenTile.Strip (plant (j-4) (first a 0) y) (j-4-13) 14 (first a 0).bits :=
    sites (j:=j-4) (w:=first a 0) (y:=y) (fun _ _ => rfl)
  rw [h (j-14-↑i) (by omega),board,face,if_pos (by omega),stock,bundle,
    card (w:=initial 0) m i l]

private theorem selectedBit :
    ∀a b : Act,
    rewind (initial 0).clock 0 10 (Bridge.raw (first a 0)) (port b-14).toNat=decide (a=b) := by
  intro a b; cases a <;> cases b <;> decide +kernel

theorem action (h : Fits x j (board j (u ++ a :: v) s)) (b : Act) :
    run x (30*u.length) (j-12*↑u.length-port b)=decide (a=b) := by
  have l : 14≤port b ∧ port b≤27 := by cases b <;> decide
  rw [show j-12*↑u.length-port b=j-12*↑u.length-14-↑(port b-14).toNat by omega,
    localBit (run_prefix h) _ (by omega),selectedBit]

theorem at_index (h : Fits x j (board j (u ++ w ++ v) s)) (k : Nat) (l : k<w.length)
    (a : Act) : run x (30*(u.length+k)) (j-12*↑(u.length+k)-port a)=decide (w[k]=a) := by
  have q : u ++ w ++ v=(u ++ w.take k) ++ w[k] :: (w.drop (k+1) ++ v) := by
    rw [←List.cons_append,←List.drop_eq_getElem_cons l,←List.append_assoc,
      List.append_assoc u (w.take k),List.take_append_drop]
  rw [q] at h
  have g := action h a
  rwa [List.length_append,List.length_take, Nat.min_eq_left (by omega)] at g

end Rule30.LampStop.Quint
