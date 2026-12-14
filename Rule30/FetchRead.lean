import Rule30.FetchLaunch
import Rule30.FetchFinish

/-!
Two fresh data at tick 129. At tick 137 the upper operand
occurs in the actual neighborhood (b,s,0). One tick later its
original ray holds b XOR s.
-/
namespace Rule30.Fetch
open Packet Plan.Packed Stride
open Forward (put)

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

theorem single (h : Ready r j s p) :
    Has r (j-458) 462 (join 1 458 (code (p 0)) (state s)) := by
  have a : Has r (j-458) 458 (code (p 0)) := h.tape 0
  exact a.append (m:=4) (b:=state s)
    (by rw [show j-458+↑(458:Nat)=j by omega];exact h.reg)

theorem window (h : Ready r j s p) :
    Has r (j-916) 920 (Cert.block (p 1) (p 0) s) := by
  have a : Has r (j-916) 458 (code (p 1)) := h.tape 1
  exact a.append (m:=462) (b:=join 1 458 (code (p 0)) (state s))
    (by rw [show j-916+↑(458:Nat)=j-458 by omega];exact single h)

theorem before (h : Ready r j s p) :
    run r 128 (j-143)=(!(p 0).1) ∧ run r 128 (j-75)=(!(p 0).2) := by
  obtain ⟨a,b,c⟩ := Cert.before (p 0) s
  have z := sound (single h) a
  rw [Cert.times.1] at z
  rw [z _ (by decide),show j-458+↑(128:Nat)+↑(187:Nat)=j-143 by omega] at b
  rw [z _ (by decide),show j-458+↑(128:Nat)+↑(255:Nat)=j-75 by omega] at c
  exact ⟨b,c⟩

theorem screen (h : Ready r j s p) :
    Has (run r 129) (j-787) 714 (Cert.snap (p 1) (p 0) s 129) := by
  have z := sound (window h) (Cert.inputs _ _ _).1
  rwa [Cert.times.2.1,show j-916+↑(129:Nat)=j-787 by omega] at z

theorem stored (h : Ready r j s p) :
    run r 129 (j-142)=(p 0).1 ∧ run r 129 (j-74)=(p 0).2 := by
  obtain ⟨_,a,b⟩ := Cert.inputs (p 1) (p 0) s
  rw [screen h _ (by decide),show j-787+↑(645:Nat)=j-142 by omega] at a
  rw [screen h _ (by decide),show j-787+↑(713:Nat)=j-74 by omega] at b
  exact ⟨a,b⟩

theorem gate (h : Ready r j s p) :
    run r 137 (j-66)=(p 0).2 ∧ run r 137 (j-65)=s ∧ run r 137 (j-64)=false := by
  obtain ⟨a,b,c,d⟩ := Cert.gate (p 0) s
  have z := sound (single h) a
  rw [Cert.times.2.2.1] at z
  rw [z _ (by decide),show j-458+↑(137:Nat)+↑(255:Nat)=j-66 by omega] at b
  rw [z _ (by decide),show j-458+↑(137:Nat)+↑(256:Nat)=j-65 by omega] at c
  rw [z _ (by decide),show j-458+↑(137:Nat)+↑(257:Nat)=j-64 by omega] at d
  exact ⟨b,c,d⟩

theorem overwrite (h : Ready r j s p) :
    Has (run r 138) (j-778) 724 (Cert.snap (p 1) (p 0) s 138) ∧
    run r 138 (j-65)=command s (p 0).2 := by
  obtain ⟨a,b⟩ := Cert.changed (p 1) (p 0) s
  have z := sound (window h) a
  rw [Cert.times.2.2.2.2.1,show j-916+↑(138:Nat)=j-778 by omega] at z
  rw [z _ (by decide),show j-778+↑(713:Nat)=j-65 by omega] at b
  exact ⟨z,b⟩

end Rule30.Fetch
