import Rule30.CompassBellCrestTempoPrelude

/-! Fixed periodic tails, one finite NAND program and a moving five-cell
detector. Every tick after release is covered. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo
open Restart (Bits)
open Five (Q Formula duration)
open Five.Tail (field leftRead)

def rounds (k : Nat) := (1696*k+12237)/12238
def width (k : Nat) := 21538+12238*rounds k
def start (k : Nat) := site k+5-↑(width k)
def build (q : Q) (f : Bits → Bits) : Encoding where
  left := (Five.Stock.code false .a).left
  right := (Five.Stock.code false .a).right
  start w := start (f w).length
  data w := List.ofFn fun i : Fin (width (f w).length) =>
    board q (f w) (start (f w).length+↑i.val)

theorem patch (q : Q) (f : Bits → Bits) (w : Bits) (i : Int) (hi : i<site (f w).length+5) :
    (build q f).row w i=board q (f w) i := by
  rw [Encoding.row]
  dsimp only [build]
  split
  · rename_i l
    rw [leftRead,(built q (f w)).west _ (by unfold start site width rounds at l;omega),field]
    congr 1
    unfold start width site at *
    omega
  rename_i l
  simp only [List.length_ofFn]
  rw [dif_pos (by unfold start at *;omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,
    show start (f w).length+↑(i-start (f w).length).toNat=i by omega]

theorem installed (q : Q) (f : Bits → Bits) (w : Bits) :
    Ready ((build q f).row w) q (f w) := by
  have h := built q (f w)
  constructor
  · intro i hi
    rw [patch _ _ _ _ (by omega)]
    exact h.1 _ hi
  intro i hi
  rw [patch _ _ _ _ (by omega),h.2 _ hi]

theorem bound (q : Q) (f : Bits → Bits) (w : Bits) :
    ((build q f).data w).length≤33775+1696*(f w).length := by
  simp only [build,List.length_ofFn]
  unfold width rounds
  omega

def orders (f : Formula) (w : Bits) := f.instructions w ++ [false,false,false,true]
def code (f : Formula) := build .c (orders f)
def release (f : Formula) := 13*(f.program.length+4)
def image (f : Formula) (w : Bits) := run ((code f).row w) (release f)

theorem length (f : Formula) (w : Bits) :
    ((code f).data w).length≤33775+1696*(f.program.length+4) := by
  have h := bound .c (orders f) w
  simp only [orders,Five.Formula.instructions,List.length_append,List.length_map,
    List.length_cons,List.length_nil] at h
  exact h

theorem computed (f : Formula) (w : Bits) : Active (image f w) 0 (.start (f.eval w)) := by
  have h := (installed .c (orders f) w).release
  rw [orders,Five.append,f.circuit w .c,show Five.execute (Five.action (f.eval w) .c)
      [false,false,false,true]=lead (f.eval w) by cases f.eval w <;> rfl] at h
  simp only [duration,Five.Formula.instructions,List.length_append,List.length_map,
    List.length_cons,List.length_nil] at h
  exact h.active

theorem reports (f : Formula) (w : Bits) (t : Nat) :
    Strip (run ((code f).row w) (release f+t)) (-↑(6*t/13)-3) 5 6 ↔
    t%delay (f.eval w)=0 := by
  rw [run_add,←Int.zero_sub]
  exact exact (computed f w) t

theorem feedback (f : Formula) (w : Bits) (n : Nat) :
    let b := f.eval w
    let y := run ((code f).row w) (release f+delay b*n)
    let j := 0-distance b*↑n
    y (j+8)=b ∧
      (∀t,sees y j t ↔ t%delay b=0) ∧
      (∀t,sees (Five.Stock.flip y (j+8)) j t ↔ t%delay (!b)=0) := by
  dsimp only
  rw [run_add]
  have h := recurring (computed f w) n
  exact ⟨bit h,exact h,exact (switch h)⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo
