import Rule30.BobbinRelayRailCountDispatch

/-!
Any number of ordinary permutation instructions can follow the count
test. The first new instruction combines the zero predicate with its
own fresh input by three different gates on distinct raw rays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
open RingScan Carry Shadow.Control
set_option Elab.async false

variable {x : Tape} {n k j : Nat} {f : Program} {a : State}

theorem advance (h : Contact.Ready x n a (Rail.stock f j)) :
    (∀ i<36,passes x 3 (n+i)=register (f j) (act (f j) a) i) ∧
    Contact.Ready (passes x 3) (n+36) (act (f j) a) (Rail.stock f (j+1)) := by
  rw [Rail.expose f j] at h
  have eq (i : Nat) (l : i<36) : drop x n i=mask (f j) i :=
    (congrFun h.tail i).trans (if_pos l)
  have raw (i : Nat) (l : i<36) : drop (passes x 3) n i=register (f j) (act (f j) a) i := by
    rw [read,h.active,Rail.compare eq _ l,output _ _ _ l]
  refine ⟨raw,?_,?_⟩
  · rw [stream,Rail.agree raw]
    exact (Rail.stored _ _ _).1
  · apply unload (q:=boundary)
    · rw [stream,Rail.agree eq,h.active,terminal]
    rw [Rec.split,h.tail,packed,Rec.tail]

theorem reaches (h : Contact.Ready x n a (Rail.stock f 0)) (j : Nat) :
    Contact.Ready (passes x (3*j)) (n+36*j) (Rail.value a f j) (Rail.stock f j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Rail.value,Rail.update,Nat.zero_add,show 3*(j+1)=3*j+3 by omega,
      passes_add,show n+36*(j+1)=n+36*j+36 by omega]
    exact (advance ih).2

def result (f : Program) (v : Bool) (j : Nat) :=
  register (f j) (Rail.value (label v) f (j+1))

theorem read (h : Ready x n k (input (Rail.stock f 0))) (j i : Nat) (hi : i<36) :
    passes (passes x 8) (3*(j+1)) (n+15+36*j+i)=result f (positive k) j i := by
  rw [show 3*(j+1)=3*j+3 by omega,passes_add,result,Rail.value,Rail.update,Nat.zero_add]
  exact (advance (reaches (ordinary h) j)).1 i hi

theorem edited (h : Ready x n k (input (Rail.stock f 0))) (v : Bool) (j i : Nat)
    (hi : i<36) :
    passes (replace (passes x 8) (n+4) v) (3*(j+1)) (n+15+36*j+i)=result f v j i := by
  rw [show 3*(j+1)=3*j+3 by omega,passes_add,result,Rail.value,Rail.update,Nat.zero_add]
  exact (advance (reaches (forced h v) j)).1 i hi

theorem gates (f : Program) (v : Bool) :
    result f v 0 6=(!v ^^ f 0) ∧ result f v 0 7=(!v || f 0) ∧
    result f v 0 11=(!v && f 0) ∧ result f v 0 9=(!v) ∧ result f v 0 15=v := by
  have a (b p : Bool) :
      let r := register b (act b (label p))
      r 6=(!p ^^ b) ∧ r 7=(!p || b) ∧ r 11=(!p && b) ∧ r 9=(!p) ∧ r 15=p := by
    decide +revert +kernel
  exact a (f 0) v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
