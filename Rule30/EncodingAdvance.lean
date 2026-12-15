import Rule30.Simulation

/-!
A fixed, input-independent warmup preserves the finite-patch
interface. Each tick adds one cell to each side of the patch.
Both exterior periods evolve outwards at unit speed.
-/
namespace Rule30

namespace Period

def update (p : Period) (f : Bool → Bool → Bool → Bool) : Period :=
  ⟨List.ofFn fun i : Fin p.bits.length =>
      f (p.read i.val) (p.read (i.val+1)) (p.read (i.val+2)),
    by rw [List.length_ofFn]; exact p.positive⟩

theorem update_read (p : Period) (f : Bool → Bool → Bool → Bool) (i : Nat) :
    (p.update f).read i=f (p.read i) (p.read (i+1)) (p.read (i+2)) := by
  simp only [read,update,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    Nat.mod_mod,Nat.mod_add_mod]

end Period

namespace Encoding
variable (e : Encoding) (w : List Bool)

/-- Keep the entire region which could depend on the initial patch. -/
def tick : Encoding where
  left := e.left.update (fun a b c => localRule c b a)
  right := e.right.update localRule
  start v := e.start v-1
  data v := List.ofFn fun k : Fin ((e.data v).length+2) =>
    step (e.row v) (e.start v-1+k.val)

private theorem west (i : Int) (h : i<e.start w) :
    e.row w i=e.left.read (e.start w-i-1).toNat := by rw [row,if_pos h]

private theorem east (i : Int) (h : e.start w+(e.data w).length≤i) :
    e.row w i=e.right.read ((i-e.start w).toNat-(e.data w).length) := by
  rw [row,if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]

theorem tick_row : e.tick.row w=step (e.row w) := by
  funext i
  rw [row]
  simp only [tick,List.length_ofFn]
  split
  · rw [Period.update_read,step,e.west w _ (by omega),e.west w _ (by omega),
      e.west w _ (by omega)]
    congr 2 <;> omega
  dsimp only
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show e.start w-1+↑(i-(e.start w-1)).toNat=i by omega]
  rw [Period.update_read,step,e.east w _ (by omega),e.east w _ (by omega),
    e.east w _ (by omega)]
  congr 2 <;> omega

def advance : Nat → Encoding
  | 0 => e
  | n+1 => (advance n).tick

theorem advance_row (n : Nat) : (e.advance n).row w=run (e.row w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,tick_row,ih,run]

theorem advance_size (n : Nat) :
    (e.advance n).start w=e.start w-↑n ∧
    ((e.advance n).data w).length=(e.data w).length+2*n := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    simp only [advance,tick,List.length_ofFn,ih.1,ih.2]
    omega

end Encoding
end Rule30
