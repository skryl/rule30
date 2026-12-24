import Rule30.BobbinLogicTailPrimeEpochSwitchStripCount

/-! A contiguous fixed-width read before the western normalization.
This permits finite prefix calculations for arbitrary payloads. -/
namespace Rule30.WriteChain.Strip

def forward (w : Word) : Nat → Word
  | 0 => w
  | n+1 => raw true (forward w n)

theorem extension (w : Word) (t : Nat) : forward w t=pad (place w t) (evolve w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [forward,ih,across,evolve,place,Nat.add_comm,←padAdd]
    have g : pad (skip (evolve w t)) (tick (evolve w t))=raw true (evolve w t) := join _
    rw [g]

private theorem firstTake (v : Word) (k : Nat) :
    atBit (v.take (k+1)) 0=atBit v 0 := by
  cases v <;> rfl

theorem raw_take (u : Bool) (w : Word) (n : Nat) :
    (raw u (w.take (n+1))).take n=(raw u w).take n := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      rw [List.take_succ_cons,raw,raw,List.take_succ_cons,List.take_succ_cons,
        firstTake,ih]

theorem forward_take (w : Word) (n t : Nat) :
    (forward (w.take (n+t)) t).take n=(forward w t).take n := by
  induction t generalizing n with
  | zero => simp [forward,List.take_take]
  | succ t ih =>
    rw [forward,forward,←raw_take,show n+(t+1)=n+1+t by omega,ih,raw_take]

theorem grow_take (b : Bool) (v : Word) (n : Nat) :
    (grow b (v.take n)).take n=(grow b v).take n := by
  rw [grow,grow,←raw_take,List.take_succ_cons]
  have a := raw_take false (b::v) n
  rw [List.take_succ_cons] at a
  rw [a]
  exact raw_take _ ((!b)::raw false (b::v)) n

theorem body_take {v w : Word} {n : Nat} (b : Bool) (k : Nat) (e : v.take n=w.take n) :
    (body b v k).take n=(body b w k).take n := by
  induction k with
  | zero => exact e
  | succ k ih => rw [body,body,←grow_take,ih,grow_take]

theorem body_add (b : Bool) (v : Word) (k m : Nat) :
    body b v (k+m)=body b (body b v k) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (grow b) ih

end Rule30.WriteChain.Strip
