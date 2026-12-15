import Rule30.DoubleRelayBalanceSwitch

/-!
The input uses X copies of true and Y copies of false in any order.
The initial finite interval has length 103 + 1024X + 1536Y.
Its left exterior is alternating and its right exterior blank.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance

def startAt (r y : Nat) := edge y-512*(r:Int)
def length (r y : Nat) := 103+1024*r+1536*y

def encoder : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := startAt (w.count true) (w.count false)
  data w := List.ofFn fun i : Fin (length (w.count true) (w.count false)) =>
    seed (w.count true) (w.count false) (startAt (w.count true) (w.count false)+i.val)

theorem size (w : List Bool) :
    (encoder.data w).length=103+1024*(w.count true)+1536*(w.count false) := List.length_ofFn

private theorem western (i : Nat) : encoder.left.read i=decide (i%2=0) := by
  have h : ∀ j : Fin 2, encoder.left.read j.val=decide (j.val=0) := by decide
  let j : Fin 2 := ⟨i%2,by omega⟩
  have e : encoder.left.read i=encoder.left.read j.val := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%2=(i%2)%2 by omega)
  rw [e,h]

private theorem eastern (i : Nat) : encoder.right.read i=false := by
  have e : encoder.right.read i=encoder.right.read 0 := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%1=0%1 by omega)
  rw [e];rfl

theorem row (w : List Bool) :
    encoder.row w=seed (w.count true) (w.count false) := by
  let r := w.count true
  let y := w.count false
  have e : encoder.start w=startAt r y := rfl
  have a : (encoder.data w).length=length r y := size w
  funext j
  rw [Encoding.row]
  split
  · rename_i p
    change j<startAt r y at p
    rw [western,e,westSeed _ _ _ p,ink]
    simp only [show (startAt r y-j-1).toNat%2=0 ↔ j%2=0 by unfold startAt edge at *;omega]
  rename_i p
  rw [e]
  dsimp only
  split
  · simp only [encoder,List.get_eq_getElem,List.getElem_ofFn]
    change seed r y (startAt r y+↑(j-startAt r y).toNat)=seed r y j
    rw [e] at p
    rw [show startAt r y+↑(j-startAt r y).toNat=j by omega]
  rename_i q
  rw [eastern,eastSeed]
  change 68+512*(r:Int)≤j
  unfold startAt edge length at *
  omega

theorem install (w : List Bool) :
    sim.Rel (start (w.count true) (w.count false)) (encoder.row w) := by
  rw [row];exact initial _ _

theorem detects (w : List Bool) :
    alarm.eventually (encoder.row w) ↔ w.count true≠w.count false := by
  rw [row,compare]

theorem pair (x y : Nat) :
    encoder.row (List.replicate x true ++ List.replicate y false)=seed x y := by
  rw [row]
  simp [List.count_replicate]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
