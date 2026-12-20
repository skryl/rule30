import Rule30.RingReleaseArrayRun

/-! The guard still works after a write. If only the end cell of
a bank differs, that very difference survives every remaining scan.
The same calculation works simultaneously in every bank, since no
assumption is made on the region preceding its remaining guard. -/
namespace Rule30.RingRelease.Array
open RingScan
open RingChoice (fence guard Guarded isolated origin band Reset stripe)
set_option Elab.async false
set_option maxHeartbeats 1500000

def address (n j : Nat) := tap n j 0
def beginAt (n j r : Nat) := edge n j+3*r

structure Rel (x y : Tape) (n j r : Nat) (b : Bool) : Prop where
  wall : stripe x (beginAt n j r) (3*(size n-r))
  equal : ∀i,beginAt n j r≤i → i<address n j → x i=y i
  data : y (address n j)=(x (address n j) ^^ b)

variable {x y : Tape} {n m j r : Nat} {b : Bool}

theorem geometry (p : 0<n) (j : Nat) :
    address n j+1=edge n (j+1) ∧
    edge n j+3*size n<address n j := by
  have a := earlier p
  have u := limit n j
  unfold address tap target
  rw [show size 0=0 from rfl] at *
  unfold base RingChoice.fence at *
  omega

theorem Rel.step (h : Rel x y n j r b) (l : r<size n) :
    Rel (scan x) (scan y) n j (r+1) b := by
  let a := beginAt n j r
  let k := address n j
  have p : 0<n := Nat.pos_of_ne_zero (fun e => by rw [e] at l;exact Nat.not_lt_zero _ l)
  have u := (geometry p j).2
  have z : a+3≤k := by unfold a k beginAt;omega
  have w : stripe x a (3+3*(size n-(r+1))) := by
    rw [show 3+3*(size n-(r+1))=3*(size n-r) by omega];exact h.wall
  have t : stripe y a (3+3*(size n-(r+1))) := by
    intro i e
    rw [←h.equal _ (by unfold a;omega) (by unfold a beginAt;omega)]
    exact w i e
  have d : ∀ i,a+3≤i → i≤k → state x i=state y i := by
    intro i lo hi
    have v : band x y (a+3) (a+3) (i-(a+3)) :=
      fun _ _ => h.equal _ (by unfold a;omega) (by unfold k at hi;omega)
    have e := v.propagate ((w.reset (by omega)).trans (t.reset (by omega)).symm)
      (i-(a+3)) (by omega)
    rwa [Nat.add_sub_of_le lo] at e
  have f : beginAt n j (r+1)=a+3 := by unfold a beginAt;omega
  constructor
  · rw [f];exact w.next
  · intro i lo hi
    rw [f] at lo
    exact congrArg Carry.bit (d (i+1) (by omega) hi)
  rw [emitted,emitted,←d k z (by omega),h.data]
  cases x (address n j) <;> cases b <;> simp [k]

theorem Rel.advance (h : Rel x y n j r b) (d : Nat) (l : r+d≤size n) :
    Rel (passes x d) (passes y d) n j (r+d) b := by
  induction d with
  | zero => exact h
  | succ d ih => exact (ih (by omega)).step (by omega)

theorem guarded (f : Fields) (a : j<m) :
    stripe (seed n m f) (edge n j) (3*size n) := by
  intro i l
  have e := guardAt (n:=n) f a i (by unfold fence;omega)
  rw [e]
  exact RingChoice.leading (size n) i l

theorem atDepth (f : Fields) (a : j<m) (l : r≤size n) :
    stripe (passes (seed n m f) r) (beginAt n j r) (3*(size n-r)) := by
  have b : Rel (seed n m f) (seed n m f) n j 0 false :=
    ⟨guarded f a,fun _ _ _ => rfl,(Bool.xor_false _).symm⟩
  simpa using (b.advance r (by omega)).wall

end Rule30.RingRelease.Array
