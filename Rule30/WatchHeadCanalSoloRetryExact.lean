import Rule30.WatchHeadCanalSoloRetryGate

/-! The immediate launch test is exactly B followed by 001. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join)

def triple (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat
def word (a b c : Bool) := join 1 32 B (triple a b c)

variable {x : Row} {j : Int}

theorem read (h : Prefix x j 32 B) :
    Prefix x j 35 (word (x (j+32)) (x (j+33)) (x (j+34))) := by
  refine ⟨h.west,h.packet.append (m:=3) ?_⟩
  have e : ∀a b c,(triple a b c).testBit 0=a ∧
      (triple a b c).testBit 1=b ∧ (triple a b c).testBit 2=c := by decide +kernel
  obtain ⟨p,q,r⟩ := e (x (j+32)) (x (j+33)) (x (j+34))
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [p];congr 1;omega
  · rw [q];congr 1;omega
  rw [r];congr 1;omega

theorem forbid {n w : Nat} (p : Prefix x j n w)
    (g : Check n w 32 [A,B,closed]) : ¬Launch (run x 11) (j+1) := by
  obtain ⟨d,e,f⟩ := p.next g
  have a : d.testBit 26=false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl <;> decide +kernel
  have b := (f.packet 26 (by decide)).symm.trans a
  rintro (u|u|u)
  all_goals
    have z := (u.packet 26 (by decide)).trans b
    exact (by decide +kernel : _ ≠ false) z

theorem check (h : Armed.Live x j) : Launch (run x 11) (j+1) ↔ Ready x j true := by
  refine ⟨fun e => ?_,Ready.launch⟩
  rcases h with a|b
  · exact False.elim (forbid a Armed.branchA e)
  have f := read b
  cases p : x (j+32) <;> cases q : x (j+33) <;> cases r : x (j+34) <;>
    rw [p,q,r] at f
  all_goals first | exact f | exact False.elim (forbid f (by decide +kernel) e)

theorem detector (h : Following x j) (l : 137≤j) :
    Alarm x ↔ ∃k : Nat,Ready (run x (11*k)) (j+↑k) true := by
  rw [h.station l]
  constructor
  · rintro ⟨k,a,b⟩
    rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc] at b
    exact ⟨k,(check a).mp b⟩
  rintro ⟨k,b⟩
  refine ⟨k,b.live,?_⟩
  rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc]
  exact b.launch

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
