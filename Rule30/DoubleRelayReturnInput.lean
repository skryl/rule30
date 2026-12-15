import Rule30.DoubleRelayReturnEdit

/-!
The input uses X copies of true and Y copies of false in any order.
The initial finite interval has length 136 + 1536X + 2560Y.
Its left exterior is alternating and its right exterior blank.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return

def startAt (r y : Nat) : Int := -65-512*(r:Int)-2048*(y:Int)
def length (r y : Nat) := 136+1536*r+2560*y

theorem leftTail (r y : Nat) (j : Int) (p : j<startAt r y) :
    seed r r y j=Balance.ink j := by
  rw [seed,Recurrent.toggle,if_neg (by unfold startAt at p;unfold back;omega),
      stock,if_neg (by unfold startAt at p;unfold line lane;omega),
      Split.leftTail _ _ _ (by unfold startAt at p;omega)]

theorem rightTail (r y : Nat) (j : Int) (p : line r y<j) : seed r r y j=false := by
  rw [seed,Recurrent.toggle,if_neg (by unfold line lane at p;unfold back;omega),
      stock,if_neg (by omega),Split.rightTail _ _ _ (by unfold line lane at p;unfold Split.line;omega)]

def encoder : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := startAt (w.count true) (w.count false)
  data w := List.ofFn fun i : Fin (length (w.count true) (w.count false)) =>
    seed (w.count true) (w.count true) (w.count false) (startAt (w.count true) (w.count false)+i.val)

theorem size (w : List Bool) :
    (encoder.data w).length=136+1536*(w.count true)+2560*(w.count false) := List.length_ofFn

private theorem leftRead (i : Nat) : encoder.left.read i=decide (i%2=0) := by
  have h : ∀ j : Fin 2, encoder.left.read j.val=decide (j.val=0) := by decide
  let j : Fin 2 := ⟨i%2,by omega⟩
  have e : encoder.left.read i=encoder.left.read j.val := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%2=(i%2)%2 by omega)
  rw [e,h]

private theorem rightRead (i : Nat) : encoder.right.read i=false := by
  have e : encoder.right.read i=encoder.right.read 0 := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%1=0%1 by omega)
  rw [e];rfl

theorem row (w : List Bool) :
    encoder.row w=seed (w.count true) (w.count true) (w.count false) := by
  let r := w.count true
  let y := w.count false
  have e : encoder.start w=startAt r y := rfl
  have a : (encoder.data w).length=length r y := size w
  funext j
  rw [Encoding.row]
  split
  · rename_i p
    change j<startAt r y at p
    rw [leftRead,e,leftTail r y _ p,Balance.ink]
    simp only [show (startAt r y-j-1).toNat%2=0 ↔ j%2=0 by unfold startAt at *;omega]
  rename_i p
  rw [e]
  dsimp only
  split
  · simp only [encoder,List.get_eq_getElem,List.getElem_ofFn]
    change seed r r y (startAt r y+↑(j-startAt r y).toNat)=seed r r y j
    rw [e] at p
    rw [show startAt r y+↑(j-startAt r y).toNat=j by omega]
  rename_i q
  rw [rightRead,rightTail]
  change line r y<j
  unfold startAt line lane length at *
  omega

theorem install (w : List Bool) :
    sim.Rel (start (w.count true) (w.count false)) (encoder.row w) := by
  rw [row];exact initial _ _ _ (by omega)

theorem first (w : List Bool) :
    First (encoder.row w) (512*w.count true+if w.count true<w.count false then 11 else 73) := by
  rw [row];exact timing _ _ _ (by omega)

theorem pair (x y : Nat) :
    encoder.row (List.replicate x true ++ List.replicate y false)=seed x x y := by
  rw [row]
  simp [List.count_replicate]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
