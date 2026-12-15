import Rule30.TwoFiveMeterRun

/-!
Observe the stationary feeder after any number of turns. The chosen
site enters a five-state device physically. The detector can answer
any Boolean question about that one site.
-/
namespace Rule30.Two.Feedback.Five.Meter
open Recurrent Packet Routing.Op

def core (n : Nat) (d : Device) (r : Row) :=
  attach (load n (Receiver.arm (11*n) d)) r

def seed (n : Nat) (d : Device) (r : Row) : Row :=
  fun i => core n d r (i-Receiver.site (11*n))

def board (n : Nat) (d : Device) (r : Row) :=
  Receiver.board (11*n) d (seed n d r)

def sample (r : Row) (n : Nat) := run (attach profile r) (11*n) 0

theorem sample_eq (r : Row) (n : Nat) : sample r n=series n r 0 :=
  (initial (x:=attach profile r) (r:=r) (fun _ h => if_pos h)
    (fun _ h => if_neg (by omega)) n).2 0 (by decide)

theorem contact (n : Nat) (d : Device) (r : Row) :
    Receiver.Ready (run (seed n d r) (11*n)) (11*n) d ∧
    run (seed n d r) (11*n) (Receiver.site (11*n))=sample r n := by
  have a : LeftEq (core n d r) (load n (Receiver.arm (11*n) d)) := fun _ h => if_pos h
  have e : Same (core n d r) r := fun _ h => if_neg (by omega)
  obtain ⟨p,g⟩ := through a e
  constructor
  · intro i hi
    unfold Receiver.focus seed
    rw [translate,show i+Receiver.site (11*n)-Receiver.site (11*n)=i by omega]
    exact p i hi
  unfold seed
  rw [translate,Int.sub_self,sample_eq]
  exact g _ (by omega)

theorem pulse (n : Nat) (d : Device) (r : Row) (u : Nat) :
    detector.fires (run (board n d r) u) ↔
      u=Receiver.date (11*n) d ∧ d.action (Receiver.result (sample r n))=0 := by
  rw [board,Receiver.pulse (contact n d r).1,(contact n d r).2]

theorem edited (n : Nat) (d : Device) (r : Row) (u : Nat) :
    let z := toggle (run (seed n d r) (11*n)) (Receiver.site (11*n))
    detector.fires (run (Receiver.board (11*n) d z) u) ↔
      11*n+u=Receiver.date (11*n) d ∧ d.action (Receiver.result (!(sample r n)))=0 := by
  have h := Receiver.edited (contact n d r).1 u
  rw [(contact n d r).2] at h
  exact h

def evolveWord : Nat → Nat → Nat
  | 0,z => z
  | n+1,z => evolveWord n (evolve (Plan.Packed.join 1 11 681 z) 11)

theorem packed {r : Row} {n z : Nat} (h : Has r 0 (1+11*n) z) :
    series n r 0=(evolveWord n z).testBit 0 := by
  induction n generalizing r z with
  | zero => exact (h 0 (by decide)).symm
  | succ n ih =>
    rw [repeat_first,evolveWord]
    apply ih
    let q := cmd.load (fun _ => false)
    have a : LeftEq (attach q r) q := fun _ hi => if_pos hi
    have b : Has (attach q r) (-11) 11 681 := (readied safe a).1
    have c : Has (attach q r) 0 (1+11*(n+1)) z := by
      intro i hi
      rw [attach,if_neg (by omega)]
      exact h i hi
    exact (b.append c).after 11 (by omega)

def input (b : Bool) : Row := fun i => if i=64 then b else false

theorem remote (b : Bool) : sample (input b) 26=(!b) := by
  have h : Has (input b) 0 (1+11*26) (b.toNat <<< 64) := by
    intro i hi
    cases b with
    | false => simp [input]
    | true =>
      change Nat.testBit (1 <<< 64) i=_
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
      simp [input]
      omega
  rw [sample_eq,packed h]
  cases b <;> decide +kernel

theorem remote_pulse (b : Bool) (u : Nat) :
    detector.fires (run (board 26 Device.skip (input b)) u) ↔
      u=Receiver.date 286 Device.skip ∧ b=true := by
  rw [pulse,remote]
  cases b <;> exact and_congr Iff.rfl (by decide)

end Rule30.Two.Feedback.Five.Meter
