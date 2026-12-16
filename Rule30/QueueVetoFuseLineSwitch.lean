import Rule30.QueueVetoFuseLineFirst

/-! A literal two-slot selector. The attempted early departure
and its unconditional fallback are present in a single ordinary
Rule 30 row. No observation at an intermediate time is needed. -/
namespace Rule30.QueueVeto.FuseLine
open Rotor.Front.Pair.Compass.Queue.Flare
open Drift.Meet (Sent selected pos station basePos incoming mask)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (slide slideRun slideWord)
open Mill.Socket (bare)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option maxRecDepth 4096
set_option Elab.async false

variable {x : Row} {u v p : Nat}

/-- A loaded pin and only the local guard required to its east. -/
theorem loaded (e : ∀ i < pos p+27,x i=if i=pos p then false else bare i) :
    Sent x p := by
  let y := fun i => if i<pos p+27 then bare i else x i
  have z := basePos p
  have g : Mill.Socket.Open y (station p) := by
    intro i l
    rw [show y i=bare i by unfold y;rw [if_pos (by omega)]]
    exact (Mill.Socket.ready _).opened _ l
  refine ⟨y,g,?_⟩
  have f : Mill.Socket.lhs (station p) false=pos p+1 := by
    rw [Mill.Socket.lhs,Mill.Socket.off,if_neg (by decide)];omega
  funext i
  rw [Mill.Socket.load,show Mill.Socket.rhs (station p)=pos p from z,f]
  by_cases b : i<pos p+27
  · rw [e _ b,show y i=bare i by unfold y;rw [if_pos b]]
    split
    · rename_i h
      rw [h,if_neg (by omega)];rfl
    split
    next h =>
      rw [h,bare,same (j:=64) (by unfold pos;omega)]
      decide
    rfl
  rw [if_neg (by omega),if_neg (by omega),show y i=x i by unfold y;rw [if_neg b]]

def setup (u v : Nat) (a : Bool) (tail : Row) : Row := fun i =>
  if i<pos v+27 then
    if i=pos u then !a else if i=pos v then false else bare i
  else tail i

variable (a : Bool) (tail : Row)

theorem source (h : u<v) :
    Sent (setup u v a tail) (if a then u else v) := by
  apply loaded
  intro i l
  have w : pos u+27≤pos v := by unfold pos;omega
  cases a <;> simp only [Bool.false_eq_true,if_true,if_false] at l ⊢
  · rw [setup,if_pos l]
    split
    next e =>
      rw [e,if_neg (by omega),bare,same (j:=63) (by unfold pos;omega)]
      decide
    rfl
  rw [setup,if_pos (by omega)]
  split
  next e => rfl
  next e => rw [if_neg (by omega)]

theorem pin (h : u<v) : setup u v a tail (pos u)=(!a) := by
  rw [setup,if_pos (by unfold pos;omega),if_pos rfl]

theorem common (i : Int) (h : i≠pos u) :
    setup u v a tail i=setup u v (!a) tail i := by simp [setup,h]

theorem choice (l : 0<u) (h : u<v) (r : Nat) :
    First (setup u v a tail) (place r) (duration ((if a then u else v)+r)) :=
  exactDelay (source a tail h) (by split <;> omega) r

end Rule30.QueueVeto.FuseLine
