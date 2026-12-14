import Rule30.WatchQuarterCode

/-!
Two schedules of a two-digit register share a single input format.
A one-pass difference in arrival time is a physical bit. The bit
selects which of the binary digits occurs at the output site.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store


def pattern (a u v : Bool) : Nat :=
  match a,u,v with
  | true,false,false => 0x40480073757
  | true,true,false => 0x6b3397c353f
  | true,false,true => 0xfc80073757
  | true,true,true => 0x79b397c353f
  | false,false,false => 0x492c3b6729e
  | false,true,false => 0x65f81e64d5e
  | false,false,true => 0x5a2c3b6729e
  | false,true,true => 0x51f81e64d5e

def Word (x : Nat) (a u v : Bool) := x%2^43=pattern a u v

variable {x : Nat} {a u v : Bool}

theorem Word.signals (h : Word x a u v) :
    x.testBit 0=a ∧ x.testBit 22=u ∧ x.testBit 35=(if a then v else u) ∧
    x.testBit 40=(if a then u && v else v) := by
  have m := Match.same (n:=43) h
  rw [m 0 (by decide),m 22 (by decide),m 35 (by decide),m 40 (by decide)]
  cases a <;> cases u <;> cases v <;> decide

theorem Word.remainder (h : Word x a u v) :
    x%4096≠1992 ∧ act 2 (block x)%4096=(if a then 3528 else 1992) ∧
      (a=false → (act 2 x).testBit 0=true ∧ act 2 x%4096≠1992) := by
  have p : Match (block x) (block (pattern a u v)) 15 := by
    have m : block x%2^55=block (pattern a u v) := by
      rw [←h]
      unfold block
      omega
    exact (Match.same m).restrict (by decide)
  have m := Match.same (n:=43) h
  have n := act_match 2 (m.restrict (show 12+2+1≤43 by decide))
  rw [show 4096=2^12 by decide,(m.restrict (show 12≤43 by decide)).clip,
    (act_match (n:=12) 2 p).clip,n 0 (by decide),n.clip]
  cases a <;> cases u <;> cases v <;> decide

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 10000 in
private theorem check : ∀ a u v : Bool,
    Banks.check 55 (fun z => safe 4 z && go 4 z%2^43==pattern a (!u) (v ^^ u)) (plan (commands 6))
      [block (pattern a u v)]=true := by decide +kernel

theorem Word.step (h : Word x a u v) :
    safe 10 (block x)=true ∧ Word (move x) a (!u) (v ^^ u) := by
  have f : block x%2^55∈[block (pattern a u v)] := by
    rw [List.mem_singleton,←h]
    unfold block
    omega
  obtain ⟨t,k⟩ := certified _ (by decide) f (check a u v)
  rw [permitted] at t
  have j := initial (go 6 (block x)) (43+(plan (commands 4)).length)
  rw [time] at j
  obtain ⟨z,l⟩ := Replay.transfer (n:=43) (commands 4) j
  rw [(combined 6 4 _).1,t,Bool.true_and,Word,move,(combined 6 4 _).2]
  rw [Bool.and_eq_true] at k
  exact ⟨z.trans k.1,l.clip.trans (beq_iff_eq.mp k.2)⟩

theorem Word.advance (h : Word x a u v) (n : Nat) :
    Word (after x n) a (Quarter.first u n) (Quarter.second u v n) := by
  induction n generalizing x u v with
  | zero =>
    rw [(Quarter.zero u v).1,(Quarter.zero u v).2]
    exact h
  | succ n ih =>
    rw [(Quarter.rotation u v n).1,(Quarter.rotation u v n).2]
    exact ih h.step.2

theorem Word.drain (h : Word x a u v) (n k : Nat) :
    safe (10*n) (pack (k+n) x)=true ∧
      go (10*n) (pack (k+n) x)=pack k (after x n) := by
  induction n generalizing x u v with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,f⟩ := h.step
    obtain ⟨l,m⟩ := through p (k+n)
    have b : pack (k+(n+1)) x=pack (k+n) (block x) := by
      rw [←Nat.add_assoc,combine (k+n) 1];rfl
    rw [b,Nat.mul_succ,Nat.add_comm (10*n), (combined _ _ _).1,
      (combined _ _ _).2,l,m,Bool.true_and]
    exact ih f

end Rule30.Watched.Control.Twelve.Stagger
