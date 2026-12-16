import Rule30.PentaTollPrintEdit
import Rule30.PentaTollContact

/-! Intervene on either raw input separately. Both changes
present the correct pair to the same 62 output stages. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
open Five (Device)
open Binary (state edge)
set_option Elab.async false
variable {x y : Row} {i : Nat} {z : Nat → Table} {v : Data} {p : Pair} {b : Bool}

def changed (p : Pair) (j : Bool) : Pair :=
  if j then (p.1,!p.2) else (!p.1,p.2)

def second (p : Pair) (t : Table) :=
  (Device.ask p.2).seq (emit (onWire t.flag) first t.codes)
def ready (m : Film) (i : Nat) (t : Table) (y : Row) (p : Pair) :=
  (second p t).Live (Fir.view (m (period*i+169)) (-78)) y (state p.1)
def future (z : Nat → Table) (v : Data) (i : Nat) :=
  gate (flight (supply (prog z v) (i+1)))

theorem same (t : Table) (p : Pair) (y : Row) :
    (t.front p).val.Live x y (state b) ↔
    ((Device.ask p.1).seq ((Device.map retain).seq (second p t))).Live x y (state b) := by
  simp only [Table.front,issue,fetch,second,Device.Live,Device.seq,List.append_assoc]

theorem secondReady {t : Table} (h : (t.front p).val.Live x y (state b)) :
    (second p t).Live (Recurrent.frame x 13) y (state p.1) := by
  have q := ((same _ _ _).mp h).split.2.split.2
  rw [Device.apply_map,Device.cost_map,show (Device.ask p.1).cost=3 by rfl,
    ←Recurrent.frame_add] at q
  change (second p t).Live _ y (retain (Five.act p.1 (state b))) at q
  rw [data] at q
  exact q

theorem live (z : Nat → Table) (v : Data) (i : Nat) :
    ((z i).front (v i)).val.Live (run (board z v) (period*i)) (Wire.splice (future z v i))
      (state (prior z v i)) := by
  have g := ((starts z v).after (runs z v) i).installed
  rw [Nat.zero_add,earlier] at g
  exact g

theorem left {t : Table} (h : (t.front p).val.Live x y (state b)) :
    (t.front (changed p false)).val.Live (Recurrent.toggle x (-1)) y (state b) := by
  rw [same] at h ⊢
  exact h.front.2

theorem replaced (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) :
    ready (edge (board z v) i j.toNat) i (z i) (Wire.splice (future z v i))
      (changed (v i) j) := by
  have g := live z v i
  cases j
  · have q := secondReady (left g)
    rw [frame,drift] at q
    unfold ready edge
    rw [if_neg (by rw [show Binary.date i false.toNat=period*i by rfl];omega),
      show Binary.date i false.toNat=period*i by rfl,
      show period*i+169-period*i=169 by omega]
    exact q
  have r := secondReady g
  rw [frame,drift,←run_add] at r
  have a : (second (changed (v i) true) (z i)).Live
      (Recurrent.toggle (Fir.view (run (board z v) (period*i+169)) (-78)) (-1))
      (Wire.splice (future z v i)) (state (v i).1) := r.front.2
  unfold ready
  change (second _ _).Live (Fir.view (edge _ i true.toNat (Binary.date i true.toNat))
    (Binary.center true.toNat)) _ _
  rw [edge.edited]
  exact a

end Rule30.Penta.Toll.Chart
