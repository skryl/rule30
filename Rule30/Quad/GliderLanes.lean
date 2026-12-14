import Rule30.Quad.GliderCone
import Rule30.QuickLibrarySteerCone

/-!
Longer glider tracks can need thousands of branches within a
single light-cone check. Use the bit-parallel lane test on just
the final 2t known sites. Material past the retained prefix is
unrestricted at the start of every segment.
-/
namespace Rule30.Quad.Glider.Lanes
open Packet Plan.Packed Ruler Quick.Seven.Library.Steer

variable {x : Row} {j : Int} {m b n a t k p : Nat}

private theorem shift (a r t : Nat) : evolve (a >>> r) t=evolve a t >>> r := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have step : update 1 (a >>> r)=update 1 a >>> r := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
      congr 3 <;> omega
    rw [evolve,step,ih,evolve]

theorem retain (h : Has x j n a) (fits : 2*t≤n)
    (ok : Cone.test (2*t) (a >>> (n-2*t)) t k=true) :
    Has (frame x t) j (n-2*t+k) (evolve a t) := by
  let u := n-2*t
  have band : Has x (j+↑u) (2*t) (a >>> u) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h _ (by unfold u;omega)]
    congr 1
    omega
  have more := Cone.sound band ok
  intro i hi
  by_cases e : i<u
  · exact after h t (m:=u) (by unfold u;omega) i e
  have z := more (i-u) (by unfold u at *;omega)
  change (evolve (a >>> u) t).testBit (i-u)=_ at z
  rw [shift,Nat.testBit_shiftRight,show u+(i-u)=i by omega] at z
  rw [z,frame]
  congr 1
  omega

def verify (m b : Nat) (p n a : Nat) : Hops → Bool
  | [] => decide (m≤n) && agree m a b
  | (t,k)::r =>
    decide (2*t≤n) && Cone.test (2*t) (a >>> (n-2*t)) t k &&
      steady a p t && verify m b (p+t) (n-2*t+k) (evolve a t) r

theorem verified {r : Hops} (h : Has x j n a) (ok : verify m b p n a r=true) :
    Quiet x j p (ticks r) ∧ Has (frame x (ticks r)) j m b := by
  induction r generalizing p n a x with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ticks,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons e r ih =>
    rcases e with ⟨t,k⟩
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨fits,check⟩,wait⟩,next⟩ := ok
    obtain ⟨u,v⟩ := ih (retain h fits check) next
    rw [ticks,add]
    exact ⟨(quiet h fits wait).append u,v⟩

end Rule30.Quad.Glider.Lanes
