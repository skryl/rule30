import Rule30.TrackFlagRecent

/-! A single contiguous interval of recent physical samples and
the public slate bits suffice. A listener joining at tick r may
discard everything before r and resume exact answers after at
most floor(3 log₂ r / 8) + 13 more ticks. -/
namespace Rule30.TrackPairRead.Recent
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Slate.Shift (strobe)
open TrackFlag.Glide (firstRule)
open DoubleRelay.Bobbin.Track
open Solo (Stamp input stamp)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {p : CTS.Program} {r t i : Nat}

def horizon (r : Nat) := r+3*r.log2/8+13

def listen (p : CTS.Program) (g : Nat → Bool) (r t : Nat) :=
  if horizon r≤t then query p (fun i => g (i-r)) t else false

theorem after (l : horizon r≤t) (h : i∈visits p t) : r≤i := by
  obtain ⟨d,y,_⟩ := interval h
  have k := Recall.large d
  have u := Nat.log2_le_self t
  by_cases b : 2*r≤t
  · omega
  have a : t≠0 := by omega
  have m : t.log2<2+r.log2 := by
    apply (Nat.log2_lt a).mpr
    have v := Nat.lt_log2_self (n:=r)
    rw [show 2+r.log2=r.log2+1+1 by omega,Nat.pow_succ]
    omega
  unfold horizon at l
  omega

theorem restored (p : CTS.Program) (f : Nat → Bool) (l : horizon r≤t) :
    listen p (fromTick f r) r t=query p f t := by
  rw [listen,if_pos l]
  apply factors
  intro i g
  dsimp only [fromTick]
  rw [Nat.add_sub_of_le (after l g)]

theorem agrees (a : Stamp p) (w : Word) (r t : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    listen p (fromTick f r) r t=if horizon r≤t then Solo.hit p f t else false := by
  dsimp only
  split
  · rename_i l
    rw [restored _ _ l,atTick a]
  rename_i l
  rw [listen,if_neg l]

theorem tail (s : Stamp p) (w : Word) (r cut : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    (∃t,cut<t ∧ listen p (fromTick f r) r t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,l,h⟩
    rw [agrees s w r t] at h
    split at h
    · exact (Solo.tail s w cut).mp ⟨t,l,h⟩
    contradiction
  intro h
  obtain ⟨t,l,u⟩ := (Solo.tail s w (cut+horizon r)).mpr h
  exact ⟨t,by omega,by rw [agrees s w,if_pos (by omega)];exact u⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (r cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ listen Fixed.source (fromTick (input (strobe Fixed.source) x) r) r t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Fixed.P)) _ r cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (r cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ listen Twin.Fixed.program (fromTick (input (strobe Twin.Fixed.program) x) r) r t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Twin.Fixed.P)) _ r cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Recent
