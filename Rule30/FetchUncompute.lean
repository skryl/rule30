import Rule30.FetchCompute

/-!
The two physical neighborhoods before the gates. The first accepts
arbitrary independent replacements for both values at tick 165. The
second also accepts any replacement for the first result at tick 186.
-/
namespace Rule30.Fetch
open Packet Plan.Packed Stride
open Forward (put)
open Forward.Cert (edited)

def commit (r : Row) (j : Int) (x y z : Bool) :=
  put (run (write r j x y) 21) (j-85) z

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

theorem inverted (h : Ready r j s p) :
    run r 139 (j-64)=(!command s (p 0).2) := by
  have v := (overwrite h).1.after (m:=722) 1 (by decide)
  have a := Cert.complement (p 1) (p 0) s
  rw [v _ (by decide),← run_add,show j-778+↑(1:Nat)+↑(713:Nat)=j-64 by omega] at a
  exact a

theorem current (h : Ready r j s p) (x y : Bool) :
    Has (write r j x y) (j-751) 686 (Cert.load (p 1) (p 0) s x y) := by
  have a := sound (window h) (Cert.widen (p 1) (p 0) s)
  rw [Cert.costs.1,show j-916+↑(165:Nat)=j-751 by omega] at a
  have b := edited (edited a 645 x) 678 y
  rw [show j-751+↑(645:Nat)=j-106 by omega,
    show j-751+↑(678:Nat)=j-73 by omega] at b
  exact b

theorem midway (h : Ready r j s p) (x y : Bool) :
    Has (run (write r j x y) 21) (j-730) 654 (Cert.mid (p 1) (p 0) s x y) := by
  have v := sound (current h x y) (Cert.compute _ _ _ _ _).2.2.2.2.1
  rwa [Cert.costs.2.2.1,show j-751+↑(21:Nat)=j-730 by omega] at v

theorem first_gate (h : Ready r j s p) (x y : Bool) :
    let w := write r j x y
    run w 20 (j-86)=(x ^^ s) ∧ run w 20 (j-85)=(s || y) ∧
    run w 20 (j-84)=false ∧ run w 21 (j-85)=toggle s x y := by
  obtain ⟨e,a,b,c,_,d⟩ := Cert.compute (p 1) (p 0) s x y
  have v := sound (current h x y) e
  rw [Cert.costs.2.1,show j-751+↑(20:Nat)=j-731 by omega] at v
  rw [v _ (by decide),show j-731+↑(645:Nat)=j-86 by omega] at a
  rw [v _ (by decide),show j-731+↑(646:Nat)=j-85 by omega] at b
  rw [v _ (by decide),show j-731+↑(647:Nat)=j-84 by omega] at c
  rw [midway h x y _ (by decide),show j-730+↑(645:Nat)=j-85 by omega] at d
  exact ⟨a,b,c,d⟩

theorem committed (h : Ready r j s p) (x y z : Bool) :
    Has (commit r j x y z) (j-730) 654 (Cert.held (p 1) (p 0) s x y z) := by
  have a := edited (midway h x y) 645 z
  rw [show j-730+↑(645:Nat)=j-85 by omega] at a
  exact a

theorem second_gate (h : Ready r j s p) (x y z : Bool) :
    let w := commit r j x y z
    run w 4 (j-81)=(!(z ^^ s)) ∧ run w 4 (j-80)=(!(s || ((p 0).2 && y))) ∧
    run w 4 (j-79)=s ∧ run w 5 (j-80)=erase s (p 0).2 y z := by
  obtain ⟨e,a,b,c,d⟩ := Cert.cleanup (p 1) (p 0) s x y z
  have v := sound (committed h x y z) e
  rw [Cert.costs.2.2.2.1,show j-730+↑(4:Nat)=j-726 by omega] at v
  rw [v _ (by decide),show j-726+↑(645:Nat)=j-81 by omega] at a
  rw [v _ (by decide),show j-726+↑(646:Nat)=j-80 by omega] at b
  rw [v _ (by decide),show j-726+↑(647:Nat)=j-79 by omega] at c
  have u := v.after (m:=646) 1 (by decide)
  rw [u _ (by decide),← run_add,show j-726+↑(1:Nat)+↑(645:Nat)=j-80 by omega] at d
  exact ⟨a,b,c,d⟩

theorem no_change (h : Ready r j s p) (x y : Bool) :
    commit r j x y (toggle s x y)=run (write r j x y) 21 := by
  funext i
  rw [commit,put]
  split
  · rename_i e
    rw [e,(first_gate h x y).2.2.2]
  rfl

end Rule30.Fetch
