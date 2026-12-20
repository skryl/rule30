import Rule30.TrackSpoolQuadBoard

/-! A common bank size for all three writes. Each high or
low in a mask directs a read at a prescribed raw site. Only
vacant records are removed. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (text sample)
set_option Elab.async false
set_option maxHeartbeats 1400000

def cap (P : Word) := (P.length+1)*Switch.capacity P
def radius (P : Word) := 8*cap P

variable {P w : Word} {p q b y : Bool}

theorem sized (P : Word) : Switch.capacity P≤cap P := by
  rw [cap,Nat.succ_mul];omega

theorem space (P : Word) (p f u : Bool) (q : Q) (b : Bool) :
    (chunk P p f u q b).length≤(P.length+1)*((P.length+1)*(P.length+1)) := by
  have h : (Switch.piece P p q.lo b).length≤(P.length+1)*(P.length+1) := by
    cases b
    · have a := Nat.mul_le_mul_left (P.length+1) (show 1≤P.length+1 by omega)
      rw [Nat.mul_one] at a
      cases q.lo <;> simp only [Switch.piece,Bool.false_eq_true,↓reduceIte,
        List.length_cons,List.length_nil] <;> omega
    exact Nat.le_trans (Switch.pieceSize _ _ _ _) (Nat.mul_le_mul_left _ (by omega))
  cases u
  · rw [chunk,if_neg Bool.false_ne_true,Nat.succ_mul];omega
  exact Nat.le_trans (Switch.pieceSize _ _ _ _) (Nat.mul_le_mul_left _ h)

theorem plenty (P : Word) (p f u g y : Bool) (q : Q) (b : Bool) :
    (text P g y (chunk P p f u q b)).length≤cap P := by
  rw [cap,Switch.capacity,Nat.mul_left_comm]
  exact Nat.le_trans (Switch.range _ _ _ _) (Nat.mul_le_mul_left _ (space _ _ _ _ _ _))

theorem measured (a : P≠[]) (l : (text P p y w).length≤cap P)
    {f : Nat → Bool → Bool} (e : ∀i,i<cap P → ∀v,f i v=(v && b)) :
    sample f (text P p y w)=if b then text P p y w else [] := by
  let u := text P p y w
  have g : (List.ofFn fun i : Fin u.length => f i u[i])=u.map (fun v => v && b) := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp only [List.getElem_ofFn,List.getElem_map]
    exact e i (Nat.lt_of_lt_of_le (by simpa using h : i<u.length) l) _
  rw [sample,g]
  cases b
  · simp [Window.trim,List.contains_iff_mem]
  simpa [u] using Switch.vacant a p y w

theorem within {i : Nat} (l : i<cap P) (q : Q) (b : Bool) : bank q b i<radius P := by
  rcases q with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;>
    simp only [bank,rank,Bool.toNat_true,Bool.toNat_false,radius] <;> omega

end Rule30.TrackSpool.Quad
