import Rule30.TrackSpoolFiveRails

/-! Full physical slot banks for zero runs, one runs, aligned 01
pairs and the two singleton writes. A wiring template decides which
of a slot's sites are conditionally high. Every output bit is read
directly from the row, with all-zero slots removed. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

inductive Shape where
  | zero | one | both
  deriving Repr, DecidableEq

def Shape.word : Shape → Word
  | .zero => [false]
  | .one => [true]
  | .both => pair
def Shape.block (q y : Bool) (v : Shape) := Lanes.text q y v.word
def Shape.mask (q y : Bool) (v : Shape) (k : Nat) := (v.block q y)[k]?.getD false
def Shape.repeat (n : Nat) : Shape → Word
  | .zero => Choice.zeros n
  | .one => Lanes.ones n
  | .both => letters n

theorem size (q y : Bool) (v : Shape) : (v.block q y).length≤48 := by
  cases q <;> cases y <;> cases v <;> decide

theorem code (q y lit : Bool) (v : Shape) :
    Window.trim ((List.range (v.block q y).length).map (fun k => v.mask q y k && lit))=
      if lit then v.block q y else [] := by
  cases q <;> cases y <;> cases lit <;> cases v <;> decide +kernel

theorem tiles (q y : Bool) (v : Shape) (n : Nat) :
    many (v.block q y) n=Lanes.text q y (v.repeat n) := by
  induction n with
  | zero => cases y <;> cases v <;> rfl
  | succ n ih =>
    rw [show v.repeat (n+1)=v.word++v.repeat n by cases v <;> rfl,
      Lanes.text_append,many,ih];rfl

namespace Rail
def form (which p : Bool) : Rail → Shape
  | outer => if !which || p then .both else .zero
  | inner => if which then (if p then .zero else .one) else .both
  | _ => .zero
def count (n : Nat) (which p : Bool) : Rail → Nat
  | outer => if which && p then n*4 else n*2
  | odd => if which then n/2 else n
  | inner => n*2
  | secondCold => if which && p then 0 else 1
  | fourthCold => if which && !p then 0 else 1

theorem limit (n : Nat) (a : 0<n) (which p : Bool) (v : Rail) :
    v.count n which p≤4*n := by
  cases v <;> cases which <;> cases p <;> simp [count] <;> omega
end Rail

def slot (x : Row) (z : Int) (s r i : Nat) (v : Rail) (q y : Bool) (w : Shape) :=
  Window.trim ((List.range (w.block q y).length).map fun k =>
    if w.mask q y k then v.read x s z r (48*i+k+1) else v.zero x s z i k)
def group (x : Row) (z : Int) (s r n : Nat) (which p q y : Bool) (v : Rail) :=
  (List.range (v.count n which p)).flatMap fun i => slot x z s r i v q y (v.form which p)
def fieldAt (x : Row) (z : Int) (s r n : Nat) (which p q y : Bool) :=
  let g := group x z s r n which p q y
  g .outer ++ g .odd ++ g .inner ++ g .secondCold ++ g .fourthCold

variable {x : Row} {z : Int} {s r i n : Nat} {b : Bool} {u : Count} {bs : Word}

theorem item (h : Live x s z u r (b::bs)) (a : u.valid b) (l : 240*(i+1)≤r)
    (v : Rail) (q y : Bool) (w : Shape) :
    slot (run x s) z s r i v q y w=if v.on u b then w.block q y else [] := by
  rw [slot,←code]
  apply congrArg Window.trim
  apply List.map_congr_left
  intro k hk
  have k' := Nat.lt_of_lt_of_le (List.mem_range.mp hk) (size _ _ _)
  rw [wires h v a (by omega),dark h v l k']
  cases w.mask q y k <;> rfl

theorem bank (h : Live x s z u r (b::bs)) (a : u.valid b)
    (l : 0<n) (t : 960*n≤r) (which p q y : Bool) (v : Rail) :
    group (run x s) z s r n which p q y v=
      if v.on u b then Lanes.text q y ((v.form which p).repeat (v.count n which p)) else [] := by
  have g := v.limit n l which p
  rw [group,Depth.repeatBank _ (if v.on u b then (v.form which p).block q y else []) _
    (fun i w => item h a (by omega) _ _ _ _)]
  cases v.on u b <;> simp only [Bool.false_eq_true,↓reduceIte,Depth.noBits,tiles]

theorem written (h : Live x s z u r (b::bs)) (a : u.valid b)
    (l : 0<n) (t : 960*n≤r) (which p q y : Bool) :
    fieldAt (run x s) z s r n which p q y=
      Lanes.text q y (if which then action n p u b else initial n u b) := by
  simp only [fieldAt,bank h a l t]
  cases u <;> cases b <;> cases which <;> cases p <;>
    simp [Rail.on,Rail.form,Rail.count,Shape.repeat,Count.valid,Count.odd,Count.p,
      initial,action,Depth.writes] at a ⊢ <;>
    first | rfl | contradiction | cases y <;> rfl

end Rule30.TrackSpool.Five
