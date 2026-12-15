import Rule30.CompassBellCrestScopeTail

/-!
Construct a finite predecessor by sweeping from high to low.
The two arbitrary boundary bits are discarded after each sweep.
Check the synchronization word before accepting any predecessor.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope

def sample (u : List Bool) (j : Nat) := u[j]?.getD false

def push (x : Row) (R : Nat) (u : List Bool) (n : Nat) :=
  localRule (x (↑R-↑n)) (sample u 0) (sample u 1)::u

def sweep (x : Row) (R n : Nat) :=
  (List.range n).foldl (push x R) [false,false]

private theorem extra (x : Row) (R n : Nat) :
    sweep x R (n+1)=push x R (sweep x R n) n := by
  rw [sweep,List.range_succ,List.foldl_append]
  rfl

theorem swept (x : Row) (R n j : Nat) (l : j<n) :
    let y := sample (sweep x R n)
    localRule (y j) (y (j+1)) (y (j+2))=x (↑R+1-↑n+↑j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [extra]
    cases j with
    | zero =>
      rw [show (R:Int)+1-↑(n+1:Nat)+↑(0:Nat)=↑R-↑n by omega]
      exact (show ∀ a b c,localRule (localRule a b c) b c=a by decide) _ _ _
    | succ j =>
      rw [show (R:Int)+1-↑(n+1:Nat)+↑(j+1:Nat)=↑R+1-↑n+↑j by omega]
      exact ih j (by omega)

def buffer (x : Row) (R : Nat) := (sweep x R (R+1)).toArray
def lookup (a : Array Bool) : Row := fun j => a[(j+1).toNat]?.getD false
def inverse (x : Row) (R : Nat) : Row := lookup (buffer x R)

theorem actual (x : Row) (R : Nat) : Match x (step (inverse x R)) R := by
  intro j l u
  have h := swept x R (R+1) j.toNat (by omega)
  dsimp only at h
  rw [show (R:Int)+1-↑(R+1:Nat)+↑j.toNat=j by omega] at h
  rw [step]
  simp only [inverse,lookup,buffer,List.getElem?_toArray,Int.sub_add_cancel,
    show (j+1).toNat=j.toNat+1 by omega,show (j+1+1).toNat=j.toNat+2 by omega]
  exact h.symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
