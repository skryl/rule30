import Rule30.RecurrentTwinClock

/-!
A physical dependency test. At any visit one may independently
change the two operands, and then independently change the output
cell. All three locations are explicit global rays. Quiet controls
give the single autonomous orbit.
-/
namespace Rule30.Recurrent.Twin
open Couple (Pair both quiet route)

def change (s : Schedule) (z : Row) (i : Nat) (e : Pair) :=
  Dual.mark (Dual.mark z (low s i) e.1) (high s i) e.2

def drive (s : Schedule) (z : Row) (i : Nat) (r : Bool) :=
  let t := 65-stage (route i)
  Ruler.frame (Dual.mark (Ruler.frame z t) (cell s i) r) (delay s i-t)

theorem here (s : Schedule) (z : Row) (i : Nat) (e : Pair) :
    zoom s (change s z i e) i = mark (zoom s z i) (route i) e := by
  funext j
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> simp [change,zoom,mark,Dual.mark,toggle,low,high]

theorem quiet_drive (s : Schedule) (z : Row) (i : Nat) :
    drive s z i false = Ruler.frame z (delay s i) := by
  have := enough s i
  change Ruler.frame (Ruler.frame z (65-stage (route i))) _ = _
  rw [← Ruler.add,Nat.add_sub_of_le (by omega)]

theorem moved (s : Schedule) (z : Row) (i : Nat) (r : Bool) :
    zoom s (drive s z i r) (i+1) =
      Ruler.frame (advanceRow (zoom s z i) (route i) r (s.gap i)) (stage (route (i+1))) := by
  have := (s.good i).1
  have := lengths (route i)
  have eq : gateRow (zoom s z i) (route i) r =
      fun j => Dual.mark (Ruler.frame z (65-stage (route i))) (cell s i) r (j-base s i) := by
    funext j
    unfold gateRow zoom
    cases r <;> simp [Dual.mark,toggle,cell,Line.translated_right]
  funext j
  unfold advanceRow
  rw [Line.translated_right,← Ruler.add,eq,Line.translated_right]
  unfold drive zoom
  dsimp only
  rw [show delay s i-(65-stage (route i))=13*s.gap i-65+stage (route (i+1)) by
    rw [delay];omega]
  congr 1
  rw [base,base,s.add]
  omega

structure Edits where
  pair : Nat → Pair
  result : Nat → Bool

def none : Edits := ⟨fun _ => quiet,fun _ => false⟩

def history (cs : List Pair) (a b : Bool) (h : Edits) : Nat → Bool
  | 0 => !(a && b)
  | i+1 => sent (route i) (digit cs i) (history cs a b h i) (h.pair i) (h.result i)

def before (s : Schedule) (cs : List Pair) (a b : Bool) (h : Edits) : Nat → Row
  | 0 => board s cs a b 0
  | i+1 => drive s (change s (before s cs a b h i) i (h.pair i)) i (h.result i)

def test (s : Schedule) (cs : List Pair) (a b : Bool) (h : Edits) (i : Nat) :=
  change s (before s cs a b h i) i (h.pair i)

theorem normal (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    before s cs a b none i = board s cs a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [before,ih]
    change drive s (board s cs a b i) i false = _
    rw [quiet_drive,board,board,next_tick,Ruler.add]

theorem unedited_test (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    test s cs a b none i = board s cs a b i := by
  rw [test,normal]
  rfl

theorem both_controls (s : Schedule) (cs : List Pair) (a b : Bool) (h : Edits) (i : Nat) :
    let z := before s cs a b h i
    Live (zoom s z i) (after s cs i) (route i) ∧
      record s z i = source (route i) (digit cs i) (history cs a b h i) ∧
      zoom s z i (-23) = (digit cs i).2 := by
  induction i with
  | zero => exact ⟨alive s cs a b 0,contact s cs a b 0,target s cs a b 0⟩
  | succ i ih =>
    have v := ih.1.marked (h.pair i)
    rw [← here] at v
    have p := v.next (s.good i) (h.result i)
    rw [v.read,here,sample,harmless _ _ _ _ (by decide),ih.2.2] at p
    change Line.At _ _ (tag ((digit cs i).2 ^^ law (both (record s (before s cs a b h i) i) (h.pair i))
      ^^ h.result i)) at p
    rw [ih.2.1] at p
    dsimp only
    rw [before,record,moved,here]
    have q := active p
    exact ⟨q.view _ quiet,q.normal _,q.fresh _⟩

theorem test_target (s : Schedule) (cs : List Pair) (a b : Bool) (h : Edits) (i : Nat) :
    test s cs a b h i (cell s i) = (digit cs i).2 := by
  change zoom s (test s cs a b h i) i (-23) = _
  rw [test,here,harmless _ _ _ _ (by decide)]
  exact (both_controls s cs a b h i).2.2

theorem intervention (s : Schedule) (cs : List Pair) (a b : Bool) (h : Edits) (i : Nat) :
    let z := test s cs a b h i
    let f := readout s z i
    record s z i = current (route i) (digit cs i) (history cs a b h i) (h.pair i) ∧
    f = (z (cell s i) ^^ law (record s z i)) ∧
    (f ^^ h.result i) = history cs a b h (i+1) ∧
    before s cs a b h (i+1) (high s (i+1)) = (f ^^ h.result i) := by
  have pair := both_controls s cs a b h i
  have q := pair.1.marked (h.pair i)
  rw [← here] at q
  have r := q.read false
  change Ruler.frame (zoom s (test s cs a b h i) i) _ (-23) =
    ((test s cs a b h i (cell s i) ^^ law (record s (test s cs a b h i) i)) ^^ false) at r
  unfold zoom at r
  rw [Line.translated_right,Bool.xor_false] at r
  have p : record s (test s cs a b h i) i =
      current (route i) (digit cs i) (history cs a b h i) (h.pair i) := by
    rw [record,test,here,sample,← show record s (before s cs a b h i) i =
      stored (zoom s (before s cs a b h i) i) (route i) by rfl,pair.2.1]
    rfl
  dsimp only
  refine ⟨p,r,?_⟩
  have e : (readout s (test s cs a b h i) i ^^ h.result i) = history cs a b h (i+1) := by
    unfold readout cell
    rw [r,p,test_target]
    rfl
  rw [e]
  exact ⟨rfl,(congrArg Prod.snd (both_controls s cs a b h (i+1)).2.1).trans (decoded _ _ _).2⟩

end Rule30.Recurrent.Twin
