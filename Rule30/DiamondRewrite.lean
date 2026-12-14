import Rule30.DiamondInput

/-!
The first pair of writes is an interface for unrestricted physical
substitution. The low site then receives a Toffoli update, followed
by a complement. The new decoder uses the later low site directly.
-/
namespace Rule30.Diamond
open Packet Plan.Packed Stride Cert
open Forward (put)
open Forward.Cert (edit edited)

def assign (r : Row) (j : Int) (u v : Bool) :=
  put (put (run r 48) (j-41) u) (j+47) v

def send (r : Row) (j : Int) (u v z : Bool) :=
  put (run (assign r j u v) 62) (j+21) z

variable {r : Row} {j : Int} {c : Bool} {p : Program}

theorem changed (h : Ready r j c p) (u v : Bool) :
    Has (assign r j u v) (j-824) (n48 c) (panel (p 1) c u v) := by
  have a := edited (edited (screen h) 783 u) 871 v
  rw [show j-824+↑(783:Nat)=j-41 by omega,
    show j-824+↑(871:Nat)=j+47 by omega] at a
  exact a.replace (Nat.le_refl _) (change (p 1) (p 0) c u v)

theorem same (h : Ready r j c p) :
    assign r j (p 0).1 (updated c (p 0).2)=run r 48 := by
  funext i
  rw [assign,put]
  split
  · rename_i hpos
    rw [hpos,(written h).2]
  rw [put]
  split
  · rename_i hpos
    rw [hpos,(written h).1]
  rfl

theorem line (h : Ready r j c p) (u v : Bool) :
    Has (run (assign r j u v) 62) (j-762) (n110 c v)
      (later (p 1) c u v 62) := by
  have a := sound (changed h u v) (second _ _ _ _).2.2.1
  rwa [times.2.2.2.1,show j-824+↑(62:Nat)=j-762 by omega] at a

theorem toffoli (h : Ready r j c p) (u v : Bool) :
    run (assign r j u v) 61 (j+20)=rewrite c u v ∧
    run (assign r j u v) 62 (j+21)=(!(rewrite c u v)) := by
  obtain ⟨check,a,_,b⟩ := second (p 1) c u v
  have f := sound (changed h u v) check
  rw [times.2.2.1] at f
  rw [f _ (by decide),show j-824+↑(61:Nat)+↑(783:Nat)=j+20 by omega] at a
  rw [line h u v _ (by cases c <;> cases v <;> decide),
    show j-762+↑(783:Nat)=j+21 by omega] at b
  exact ⟨a,b⟩

theorem ordinary (h : Ready r j c p) :
    let w := rewrite c (p 0).1 (updated c (p 0).2)
    run r 109 (j+20)=w ∧ run r 110 (j+21)=(!w) := by
  have e := toffoli h (p 0).1 (updated c (p 0).2)
  rwa [same h,← run_add,← run_add] at e

theorem corrected (h : Ready r j c p) (u v : Bool) :
    send r j u v (!(rewrite c u v))=run (assign r j u v) 62 := by
  funext i
  rw [send,put]
  split
  · rename_i hpos
    rw [hpos,(toffoli h u v).2]
  rfl

theorem register (h : Ready r j c p) (u v z : Bool) :
    Has (run (send r j u v z) 178) (j-584) 512 (result (p 1) (route c u z)) := by
  have a := edited (line h u v) 783 z
  rw [show j-762+↑(783:Nat)=j+21 by omega] at a
  have b := sound a (finish (p 1) c u v z)
  rwa [times.2.2.2.2,show j-762+↑(178:Nat)=j-584 by omega] at b

end Rule30.Diamond
