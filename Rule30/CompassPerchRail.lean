import Rule30.CompassPerchCandidate

/-!
An arbitrary fixed cut in ray coordinates cannot replace the moving
tap schedule. The entire future to the right of that cut agrees on
all sufficiently late singleton trials. This is a pointwise bound
for each one installed row and one chosen cut.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open Plan (Target)

def rail (x : Row) (r : Int) (u v : Nat) := frame x u (r+↑v)
def horizon (p : Program) (w : Word) (r : Int) := w.length+(top p-r).toNat+1

theorem late {p : Program} {w : Word} {r : Int} {i : Nat}
    (h : horizon p w r≤i) : ray p w i<r := by
  have g := deep (board p w) (index p w i+1)
  rw [(board p w).early 0 (Nat.zero_le _)] at g
  change _≤top p at g
  unfold horizon at h
  unfold ray beam index at *
  omega

theorem repeated {p : Program} {w : Word} {r : Int} {i t : Nat}
    (a : candidate p w i t) (h : horizon p w r≤i) :
    rail (look p w i t) r=rail (raw p w) r := by
  funext u v
  have b := late h
  rw [picture a,rail,rail]
  apply Ruler.same _ u _ (Int.le_refl _)
  intro j l
  exact clear _ _ _ _ (Int.lt_of_lt_of_le b (by omega))

theorem powers (s : Queue.Splice) (k : Nat) (r : Int)
    (a : s.tap k<r) (c : Nat) :
    rail (s.row (2^k*c)) r=rail s.u r := by
  funext u v
  rw [rail,rail]
  apply Ruler.same _ u _ (Int.le_refl _)
  intro j l
  have h := s.periodic 0 k c j (by omega)
  rwa [Nat.zero_add,s.zero] at h

def Test := (Nat → Nat → Bool) → Prop
def accept (p : Target) (w : Word) (r : Int) (A : Test) (i : Nat) :=
  i%p.prog.size=p.mark.val ∧ candidate p.prog w i (date p.prog w i) ∧
    A (rail (look p.prog w i (date p.prog w i)) r)

theorem bounded (p : Target) (w : Word) (r : Int) (A : Test) :
    (∃ i, accept p w r A i) ↔
    ∃ i<horizon p.prog w r+p.prog.size, accept p w r A i := by
  refine ⟨?_,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rintro ⟨i,u⟩
  by_cases a : i<horizon p.prog w r+p.prog.size
  · exact ⟨i,a,u⟩
  let k := horizon p.prog w r
  let j := k+(i-k)%p.prog.size
  obtain ⟨z,b,f⟩ := u
  have hi : k≤i := by unfold k;omega
  have hj : k≤j := Nat.le_add_right ..
  have e : j%p.prog.size=p.mark.val := by
    rw [←z,show j=k+_ from rfl,Nat.add_mod_mod,Nat.add_sub_of_le hi]
  have g := within p.prog w j (by unfold k horizon at hj;omega)
  have d := Nat.mod_lt (i-k) p.prog.positive
  refine ⟨j,Nat.add_lt_add_left d k,e,g,?_⟩
  rw [repeated b hi] at f
  rwa [repeated g hj]

end Rule30.Rotor.Front.Pair.Compass.Perch
