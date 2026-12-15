import Rule30.ForwardLoomFunnelSweep

/-! The packet is absent throughout the initial tape and prior
outputs. Its generation marks the start of unbounded growth. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

def clean (w : Word) := ∀ n,(w.drop n).take 2≠packet
def written (c : CTS.Config program) := c.tape.take 2=packet

variable (xs : Word) (v : Bool)

theorem initial : clean (words xs v) := by
  induction xs with
  | nil =>
    intro n
    match n with
    | 0 => exact fun e => Bool.false_ne_true (List.cons.inj e).1
    | 1 => cases v <;> decide
    | _+2 => simp [words,packet,List.drop_succ_cons]
  | cons a xs ih =>
    intro n
    match n with
    | 0 => exact fun e => Bool.false_ne_true (List.cons.inj (List.cons.inj e).2).1
    | 1 => exact fun e => Bool.false_ne_true (List.cons.inj e).1
    | 2 => exact fun e => Bool.false_ne_true (List.cons.inj e).1
    | 3 => exact fun e => Bool.false_ne_true (List.cons.inj e).1
    | n+4 => exact ih n

theorem fresh (i : Nat) (l : i≤size xs.length) : clean (stage xs v i).tape := by
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · intro n
    rw [(ordinary xs v i h).1,List.drop_drop]
    exact initial xs v _
  rw [entered]
  intro n
  cases v <;> cases n <;> simp [token,packet]

theorem drains (i : Nat) : stage xs false (size xs.length+i)=token false := by
  rw [stage,Flare.Focus.Path.state,Flare.Focus.Path.plus,←Flare.Focus.Path.state,←stage,entered]
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem replicated (i : Nat) :
    List.replicate i true++packet=List.replicate (i+2) true := by
  rw [List.replicate_succ',List.replicate_succ',List.append_assoc]
  rfl

theorem returns (i : Nat) : iterateSource CTS.next (train i) 4=train (i+1) := by
  let atPhase (p : Fin program.size) (n : Nat) : CTS.Config program :=
    ⟨p,List.replicate n true⟩
  have a : CTS.next (train i)=atPhase ⟨0,by decide⟩ (i+3) := by
    change (⟨⟨(3+1)%4,by decide⟩,List.replicate (i+1) true++packet⟩ : CTS.Config program)=_
    rw [replicated]
  have b : CTS.next (atPhase ⟨0,by decide⟩ (i+3))=atPhase ⟨1,by decide⟩ (i+2) := by
    change (⟨⟨1,by decide⟩,List.replicate (i+2) true++[]⟩ : CTS.Config program)=_
    rw [List.append_nil]
  have c : CTS.next (atPhase ⟨1,by decide⟩ (i+2))=atPhase ⟨2,by decide⟩ (i+2) := by
    change (⟨⟨2,by decide⟩,List.replicate (i+1) true++[true]⟩ : CTS.Config program)=_
    rw [←List.replicate_succ']
  have d : CTS.next (atPhase ⟨2,by decide⟩ (i+2))=train (i+1) := by
    change (⟨⟨3,by decide⟩,List.replicate (i+1) true++packet⟩ : CTS.Config program)=_
    rw [replicated]
    rfl
  rw [iterateSource,a,iterateSource,b,iterateSource,c,iterateSource,d,iterateSource]

theorem grows (k : Nat) : stage xs true (size xs.length+1+4*k)=train k := by
  induction k with
  | zero => exact generated xs
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,stage,Flare.Focus.Path.state,Flare.Focus.Path.plus,
      ←Flare.Focus.Path.state,←stage,ih,returns]

theorem inexhaustible (i : Nat) : ¬CTS.halted (stage xs true i) := by
  intro h
  have a (j : Nat) : stage xs true (i+j)=stage xs true i := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [←Nat.add_assoc,stage,Flare.Focus.Path.successor,←stage,ih,CTS.next]
      rw [show (stage xs true i).tape=[] from h]
  have e := a (size xs.length+1+4*i-i)
  rw [Nat.add_sub_of_le (by omega),grows] at e
  rw [←e] at h
  exact (by simp [CTS.halted,train] : ¬CTS.halted (train i)) h

theorem absent (i : Nat) :
    clean (stage xs false i).tape ∧ ¬target.marked (stage xs false i) := by
  by_cases z : i<size xs.length
  · exact ⟨fresh xs false i (by omega),(ordinary xs false i z).2⟩
  rw [show i=size xs.length+(i-size xs.length) by omega,drains]
  exact ⟨fun n => by simp [token,packet],fun h => (by decide : (none:Option Bool)≠some true) h.2⟩

theorem writes : Halts CTS.next written (task xs v) ↔ v=true := by
  cases v with
  | false =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    exact (absent xs i).1 0 h
  | true =>
    exact iff_of_true ⟨size xs.length+1,show written (stage xs true _) by rw [generated];rfl⟩ rfl

theorem marks : Halts CTS.next target.marked (task xs v) ↔ v=true := by
  cases v with
  | false =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    exact (absent xs i).2 h
  | true =>
    have h : target.marked (stage xs true (size xs.length)) := by rw [entered];exact ⟨rfl,rfl⟩
    exact iff_of_true ⟨_,h⟩ rfl

end Rule30.ForwardLoom.Funnel
