import Rule30.CompassBellCrestFivePrelude

/-!
A finite program can release its physical result directly into the
infinite stock. The input dimensions and program never change either
period. The observation in this installation is on a moving ray.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Five.Tail
open Restart (Bits)

def rounds (k : Nat) := (1696*k+12237)/12238
def width (k : Nat) := 13293+12238*rounds k
def start (k : Nat) := site k+5-↑(width k)
def build (q : Q) (f : Bits → Bits) : Encoding where
  left := (Stock.code false .a).left
  right := (Stock.code false .a).right
  start w := start (f w).length
  data w := List.ofFn fun i : Fin (width (f w).length) =>
    board q (f w) (start (f w).length+↑i.val)

set_option exponentiation.threshold 13000 in
theorem leftRead (i : Nat) :
    (Stock.code false .a).left.read i=period.testBit (12237-i%12238) := by
  have h := Stock.left false .a (-13288-↑i-1) (by omega)
  rw [Stock.seed,Encoding.row,show (Stock.code false .a).start []= -13288 by rfl,
    if_pos (by omega),show ((-13288:Int)-(-13288-↑i-1)-1).toNat=i by omega] at h
  rw [h,period,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and]

theorem patch (q : Q) (f : Bits → Bits) (w : Bits) (i : Int) (hi : i<site (f w).length+5) :
    (build q f).row w i=board q (f w) i := by
  rw [Encoding.row]
  dsimp only [build]
  split
  · rename_i l
    rw [leftRead,(built q (f w)).west _ (by unfold start site width rounds at l;omega),field]
    congr 1
    unfold start width at *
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
    ((build q f).data w).length≤25530+1696*(f w).length := by
  simp only [build,List.length_ofFn]
  unfold width rounds
  omega

def code (f : Formula) := build .c f.instructions

theorem result (f : Formula) (w : Bits) (n : Nat) :
    Stock.Supply (run ((code f).row w) (13*f.program.length+65*n)) (-30*↑n) false
      (if f.eval w then .d else .c) := by
  have p := (installed .c f.instructions w).forever (5*n)
  rw [Stock.cycle,f.circuit w .c,action,Formula.instructions,List.length_map,
    show 13*(5*n)=65*n by omega,show -6*↑(5*n)= -30*↑n by omega] at p
  exact p

theorem repeated (f : Formula) (w : Bits) (n : Nat) :
    let y := run ((code f).row w) (13*f.program.length+65*n)
    y (-30*↑n)=f.eval w ∧ Strip y (-30*↑n-19) 19 (packet false) := by
  have h := result f w n
  refine ⟨?_,h.packet⟩
  have t := h.1 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at t
  exact t.trans (by cases f.eval w <;> rfl)

end Rule30.HiddenTile.Difference.Pivot.Five.Tail
