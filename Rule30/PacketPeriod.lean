import Rule30.PacketEdit
import Rule30.PacketArchive

/-!
Finite input and periodic exteriors. The same 456-bit left background
and blank right background suffice for arbitrary finite programs followed
by the alternating command. Longer cyclic programs are also allowed.
-/
namespace Rule30.Diagonal.Packets
open Forward (Op)

variable {w : Stream} {m k : Nat}

theorem far (x : Bool) (w : Stream) (i : Int) (hi : i ≤ -461) :
    seed x w i = (pre (w ((-i-5).toNat/456)) false).testBit (455-(-i-5).toNat%456) := by
  rw [seed,if_neg (by omega),if_neg (by omega)]
  dsimp only
  rw [if_neg (by omega)]

theorem exterior (x : Bool) (h : Cycle (shift w k) m) (i : Int)
    (hi : i ≤ -461-456*k) : seed x w (i-456*m) = seed x w i := by
  let j := (-i-5).toNat/456
  have e : w (j+m) = w j := by
    have a := h.2 (j-k)
    unfold shift at a
    rw [show j-k+m+k=j+m by unfold j;omega,show j-k+k=j by unfold j;omega] at a
    exact a
  rw [far _ _ _ (by omega),far _ _ _ (by omega),
      show (-(i-456*m)-5).toNat/456=j+m by unfold j;omega,
      show (-(i-456*m)-5).toNat%456=(-i-5).toNat%456 by omega,e]

def finiteProgram (u : List Op) : Stream := fun i => u[i]?.getD 1

theorem finite_cycle (u : List Op) (le : u.length ≤ k) :
    Cycle (shift (finiteProgram u) k) 1 := by
  refine ⟨by decide,?_⟩
  intro i
  simp [shift,finiteProgram,List.getElem?_eq_none (show u.length ≤ i+1+k by omega),
        List.getElem?_eq_none (show u.length ≤ i+k by omega)]

theorem fixed (u : List Op) (x : Bool) (i : Int) :
    (i≤ -461-456*u.length → seed x (finiteProgram u) i = seed false alternate i) ∧
    (0≤i → seed x (finiteProgram u) i = false) := by
  constructor
  · intro hi
    rw [far _ _ _ (by omega),far _ _ _ (by omega),finiteProgram,
      List.getElem?_eq_none (by omega)]
    rfl
  intro hi
  rw [seed,if_pos hi]

theorem finite_motion (u : List Op) (x : Bool) (pos : 0<k) (le : u.length ≤ k) :
    Boundary (pairAt (seed x (finiteProgram u)) (84*k))
      (front (cut k) (track (finiteProgram u) x k)) :=
  physical_boundary pos (finite_cycle u le) x

theorem initial_switch (w : Stream) (z : Bool) :
    input z w = edit (input false w) 2 z := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl
  | j+3 =>
    have e (x : Bool) : input x w (j+3) = stream w (j+1) := by
      have a := congrFun (start x w).data (j+1)
      rw [Sections.drop,show 2+(j+1)=j+3 by omega, marked,if_neg (by omega)] at a
      exact a
    rw [edit,if_neg (by omega),e,e]

theorem period_one (s : Bool) (pos : 0<k) :
    let t := pairAt (seed s alternate) (84*k)
    let v := pairAt (seed s alternate) (84*(k+1))
    let j := front (cut k) (track alternate s k)
    Boundary t j ∧ Boundary v (move t j) ∧
    v (move t j) = (true,!(t j).2) ∧
    move t j = if (t j).2 then j+232 else j+224 := by
  dsimp only
  rw [physical,physical]
  have b := boundary pos (alternate_cycle k) s
  have a := autonomous pos (alternate_cycle k) s b
  dsimp only at a
  obtain ⟨h,j,n,d,_⟩ := a
  rw [negation] at j
  refine ⟨b,n,by rw [d,j,h],?_⟩
  rw [move,j,h]
  cases track alternate s k <;> rfl

end Rule30.Diagonal.Packets
