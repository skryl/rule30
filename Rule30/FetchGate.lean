import Rule30.FetchRead

/-!
Use a copy of the trajectory to set the command, then the selector,
then the two data. The final certificate covers every independent
assignment and returns the whole next pair.
-/
namespace Rule30.Fetch
open Packet Plan.Packed Stride
open Forward (put)
open Forward.Cert (edited)

def issue (r : Row) (j : Int) (q : Bool) := put (run r 138) (j-65) q
def decision (r : Row) (j : Int) (q : Bool) := run (issue r j q) 25
def set (r : Row) (j : Int) (q e : Bool) := put (decision r j q) (j-79) e
def bank (r : Row) (j : Int) (q e : Bool) := run (set r j q e) 2
def assign (r : Row) (j : Int) (q e x y : Bool) :=
  put (put (bank r j q e) (j-106) x) (j-73) y
def finish (r : Row) (j : Int) (q e x y : Bool) :=
  run (assign r j q e x y) 147

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

theorem controls (h : Ready r j s p) (q : Bool) :
    Has (decision r j q) (j-753) 688 (Cert.inner (p 1) (p 0) s q) ∧
    decision r j q (j-79)=select s (p 0).2 q := by
  have a := edited (overwrite h).1 713 q
  rw [show j-778+↑(713:Nat)=j-65 by omega] at a
  obtain ⟨b,c⟩ := Cert.steered (p 1) (p 0) s q
  have z := sound a b
  rw [Cert.times.2.2.2.2.2,show j-778+↑(25:Nat)=j-753 by omega] at z
  rw [z _ (by decide),show j-753+↑(674:Nat)=j-79 by omega] at c
  exact ⟨z,c⟩

theorem selected (h : Ready r j s p) (q e : Bool) :
    Has (set r j q e) (j-753) 688 (Cert.near (p 1) (p 0) s q e) := by
  have z := edited (controls h q).1 674 e
  rw [show j-753+↑(674:Nat)=j-79 by omega] at z
  exact z

theorem blank_cell (h : Ready r j s p) (q e : Bool) :
    run (set r j q e) 1 (j-107)=(!(p 0).1) ∧ run (set r j q e) 1 (j-74)=false := by
  have z := (selected h q e).after (m:=686) 1 (by decide)
  obtain ⟨a,b,_⟩ := Cert.written (p 1) (p 0) s q e
  rw [z _ (by decide),show j-753+↑(1:Nat)+↑(645:Nat)=j-107 by omega] at a
  rw [z _ (by decide),show j-753+↑(1:Nat)+↑(678:Nat)=j-74 by omega] at b
  exact ⟨a,b⟩

theorem local_bank (h : Ready r j s p) (q e : Bool) :
    Has (bank r j q e) (j-751) 684 (Cert.pair (p 1) (p 0) s q e) := by
  have z := (selected h q e).after (m:=684) 2 (by decide)
  rw [show j-753+↑(2:Nat)=j-751 by omega] at z
  exact z

theorem written (h : Ready r j s p) (q e : Bool) :
    bank r j q e (j-106)=(p 0).1 ∧ bank r j q e (j-73)=copy s (p 0).2 q := by
  obtain ⟨_,_,a,b⟩ := Cert.written (p 1) (p 0) s q e
  rw [local_bank h q e _ (by decide),show j-751+↑(645:Nat)=j-106 by omega] at a
  rw [local_bank h q e _ (by decide),show j-751+↑(678:Nat)=j-73 by omega] at b
  exact ⟨a,b⟩

theorem output (h : Ready r j s p) (q e x y : Bool) :
    Has (finish r j q e x y) (j-604) 462
      (Cert.result (p 1) (route s (p 0).2 q e x y)) := by
  have a := edited (edited (local_bank h q e) 645 x) 678 y
  rw [show j-751+↑(645:Nat)=j-106 by omega,
    show j-751+↑(678:Nat)=j-73 by omega] at a
  have z := sound a (Cert.finish _ _ _ _ _ _ _)
  rw [Cert.times.2.2.2.1,show j-751+↑(147:Nat)=j-604 by omega] at z
  exact z

end Rule30.Fetch
