import Rule30.CompassQueueFlareReelTwinFirst

/-! The one-pair branch is a true recurring orbit of the local four-column decoder. The strobe at every high is selected directly from the preceding low contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

private def prefixAt : Nat → Nat
  | 0 | 1 | 2 | 3 => 10
  | 4 => 11
  | 5 => 9
  | 6 => 14
  | 7 => 3
  | 8 => 4
  | 9 => 7
  | _ => 1

private theorem subset : ∀i : Fin 11,
    Latch.hold i.val &&& Center.Masks.repeatBlock 16 (2^(prefixAt i.val)) 10=Latch.hold i.val :=
  by decide +kernel

private theorem small (h : Latch.Guard x r) (l : r<11) :
    word x 6 4=prefixAt r := by
  have z := congrArg (fun q : Nat => q.testBit (word x 6 14)) (subset ⟨r,l⟩)
  dsimp only at z
  rw [Nat.testBit_and,h.2,Bool.true_and,Center.Masks.repeat_bit,Nat.testBit_two_pow,
      Bool.and_eq_true] at z
  exact (Port.shrink _ _ 14 4 (by decide)).symm.trans (of_decide_eq_true z.2).symm

def sig (r : Nat) :=
  (bit (44+39*(6+↑r)+(2-6))).toNat+
    2*((prefixAt r).testBit 1).toNat+4*((prefixAt r).testBit 3).toNat

theorem pattern (h : Latch.Guard x r) (l : r<11) : trio x=sig r := by
  have v : x 7=(prefixAt r).testBit 1 :=
    (word_bit _ 6 (show 1<4 by decide)).symm.trans (by rw [small h l])
  have u : x 9=(prefixAt r).testBit 3 :=
    (word_bit _ 6 (show 3<4 by decide)).symm.trans (by rw [small h l])
  rw [trio,h.1 _ (by decide),v,u];rfl

def Stable (f : Nat → Row) (s : Nat) :=
  ∀ r : Nat,Latch.Guard (f (s+r)) (r%11)

theorem Stable.repeat (u : Stable f s) (n : Nat) : Stable f (s+22*n) := by
  intro r
  rw [Nat.add_assoc,←show (22*n+r)%11=r%11 by omega]
  exact u _

theorem Stable.ready (u : Stable f s) : Latch.highAt f s=s+3 := by
  have h : Latch.Guard (f s) 0 := u 0
  have e : f s 7=true := (word_bit _ 6 (show 1<6 by decide)).symm.trans (by rw [h.low];rfl)
  rw [Latch.highAt,e,if_pos rfl]

theorem Stable.next (u : Stable f s) (l : 1≤k) :
    read f (s+22*k)=low [false,true] := by
  have p : Latch.Guard (f (s+22*k-2)) 9 := by
    rw [show s+22*k-2=s+(22*k-2) by omega,←show (22*k-2)%11=9 by omega];exact u _
  have q : Latch.Guard (f (s+22*k-1)) 10 := by
    rw [show s+22*k-1=s+(22*k-1) by omega,←show (22*k-1)%11=10 by omega];exact u _
  have r : Latch.Guard (f (s+22*k)) 0 := by
    rw [←show (22*k)%11=0 by omega];exact u _
  have e : f (s+22*k) 2=true := r.1 2 (by decide)
  rw [read,decode,e,Bool.not_true,Bool.and_false,tag,pattern r (by decide),pattern q (by decide),pattern p (by decide)]
  rfl

theorem Stable.high (u : Stable f s) :
    read f (s+3)=high [true] ∧ f (s+3) 9=true := by
  have p : Latch.Guard (f (s+1)) 1 := u 1
  have q : Latch.Guard (f (s+2)) 2 := u 2
  have r : Latch.Guard (f (s+3)) 3 := u 3
  have e : f (s+3) 2=true := r.1 2 (by decide)
  rw [read,show s+3-2=s+1 by omega,show s+3-1=s+2 by omega,
    decode,e,Bool.not_true,Bool.and_false,tag,pattern r (by decide),pattern q (by decide),pattern p (by decide)]
  exact ⟨rfl,r.six.2.2.2.1⟩

theorem single_states (e : a≠b) (k : Nat) :
    read (lane a b) (pairTime k)=low [false,true] ∧
    read (lane a b) (Latch.highAt (lane a b) (pairTime k))=high [true] := by
  have u : Stable (lane a b) 17 := guard e
  have w := u.repeat k
  rw [pairTime,w.ready]
  refine ⟨?_,w.high.1⟩
  cases k with
  | zero =>
    rw [show 17+22*0=17 by decide,eight]
    cases a <;> cases b <;> first | rfl | contradiction
  | succ k => exact u.next (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
