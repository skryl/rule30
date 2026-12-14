import Rule30.MiniSpread
import Rule30.MiniArchive

/-!
A single intervention reaches every later contact. In parallel the
first two targets are read and written on their original rays.
Arbitrarily long finite sets of these observations share one return
period, on both the ordinary and the single-change orbit.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)

variable {xs : Records} {x : Bool} {a : Nat}

theorem contacts (xs : Records) (x : Bool) (a : Nat) (far : 94*xs.length≤a)
    (h : Bool) (k : Nat) :
    right (trial (row xs x) a h) (28*k) (site a-40*k)=(!h) := by
  cases h with
  | false =>
    have e := resumed (row xs x) a (28*k) (-40*k)
    rw [show site a+ -40*(k:Int)=site a-40*k by omega,
      show (-25696:Int)+ -40*k= -25696-40*k by omega] at e
    exact e.trans (spread (front (row xs x) a) (stable _ _ _ (by omega)) k)
  | true =>
    rw [(activation xs x a far).ordinary,Ground.right,← run_add,
      show tick a+28*k=28*(a+k)+9 by unfold tick;omega,
      show site a-40*k+↑(28*k:Nat)=ray (a+k)+↑(28*(a+k)+9:Nat) by unfold site ray;omega]
    exact (activation xs x (a+k) (by omega)).value

theorem trial_blank (xs : Records) (x : Bool) (a : Nat) (h : Bool) :
    ∀ i>(1:Int)+↑(tick a), trial (row xs x) a h i=false := by
  intro i hi
  rw [trial,Forward.put,if_neg (by unfold site tick at *;omega)]
  have e := quiet (r:=row xs x) (b:=1) (fun j hj => exterior _ _ _ (by omega))
    (tick a) (i-tick a) (by omega)
  rwa [Ground.right,Int.sub_add_cancel] at e

def delay (lim n : Nat) := 2^(25738+40*lim)*n

theorem again (xs : Records) (x : Bool) (a lim : Nat) (far : 94*xs.length≤a)
    (le : a≤lim) (h : Bool) (n : Nat) :
    Uses (right (trial (row xs x) a h) (delay lim n)) (site a) (eval xs x a) h := by
  let v := trial (row xs x) a h
  have e (t : Nat) (i : Int) (lo : site a-40≤i) :
      right (right v (delay lim n)) t i = right v t i := by
    rw [← Ground.add]
    exact returns (trial_blank _ _ _ _) (n:=25738+40*lim) (by
      unfold site at lo;unfold tick;omega) _ _
  have g := functions xs x a far h
  exact ⟨(e _ _ (by omega)).trans g.incoming,(e _ _ (by omega)).trans g.old,
    (e _ _ (by omega)).trans g.first_write,(e _ _ (by omega)).trans g.linked,
    (e _ _ (by omega)).trans g.second_old,(e _ _ (by omega)).trans g.second_write⟩

theorem together (xs : Records) (x : Bool) (a lim : Nat) (far : 94*xs.length≤a)
    (le : a≤lim) (h : Bool) (n : Nat) :
    let v := trial (row xs x) a h
    Uses (right v (delay lim n)) (site a) (eval xs x a) h ∧
    ∀ k, a+k≤lim → right v (delay lim n+28*k) (site a-40*k) = (!h) := by
  refine ⟨again _ _ _ _ far le h n,?_⟩
  intro k hk
  exact (returns (trial_blank xs x a h) (j:=site a-40*k) (n:=25738+40*lim)
    (by unfold tick site;omega) n (28*k)).trans (contacts xs x a far h k)

end Rule30.Diagonal.Packets.Mini.Contact
