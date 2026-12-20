import Rule30.TrackSpoolDecideRun

/-! Decidability on every properly encoded Weave input, in either
starting phase. This is specific to the family of payloads (01)^d.
There is no hypothesis about the number or spacing of input zeros. -/
namespace Rule30.TrackSpool.Settle
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem joined (v : Tokens) (h : cold v=0) :
    decode true v=letters v.sum := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases a with
    | zero => simp [cold] at h
    | succ n =>
      rw [decode,List.flatMap_cons,←decode,ih h,List.sum_cons]
      exact Line.extend _ _

theorem pure (v : Tokens) (ne : v≠[]) (h : cold v=0) : 0<v.sum := by
  cases v with
  | nil => contradiction
  | cons a v =>
    cases a with
    | zero => simp [cold] at h
    | succ n => rw [List.sum_cons];omega

def Outcome (s : Weave.State) (b : Bool) : Prop :=
  if b then s.2=[] else ∃ n : Nat, 0<n ∧ s=(true,letters n)

theorem solved (d : Nat) (r p : Bool) (v : Tokens) :
    Outcome ((driver d).state (p,decode r v) (solve d r p v).2) (solve d r p v).1 := by
  induction r,p,v using solve.induct d with
  | case1 r p => rw [solve];simp [Outcome,Weave.Machine.state,decode]
  | case2 r p v ne ok =>
    rw [solve,dif_neg ne,dif_pos ok]
    simp [ready] at ok
    obtain ⟨⟨rfl,rfl⟩,h⟩ := ok
    exact ⟨v.sum,pure v ne h,congrArg (Prod.mk true) (joined v h)⟩
  | case3 r p v ne step t ih =>
    rw [solve,dif_neg ne,dif_neg step]
    dsimp only
    rw [Nat.add_comm,Weave.Machine.advance]
    have e : (driver d).state (p,decode r v) 1=
        ((scan d r p p v).1,decode p (scan d r p p v).2) := commute _ _ _ _ _
    rw [e];exact ih

theorem answer (d : Nat) (p : Bool) (w : Word) :
    Outcome ((driver d).state (p,w) (classify d p w).2) (classify d p w).1 := by
  have e := solved d false p (w.map Bool.toNat)
  rw [load] at e
  exact e

theorem grows (d n k : Nat) :
    (driver d).state (true,letters n) k=(true,letters (d^k*n)) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul];rfl
  | succ k ih =>
    rw [Weave.Machine.state,ih,Nat.pow_succ',Nat.mul_assoc]
    exact aligned _ _ _

/-- The returned index bounds all uncertainty about the future.
If d=0 even the pure case is empty after one further turn. -/
theorem future (d : Nat) (p : Bool) (w : Word) :
    let z := classify d p w
    if z.1 then ∀ k,((driver d).state (p,w) (z.2+k)).2=[]
    else ∃ n : Nat, 0<n ∧ ∀ k, (driver d).state (p,w) (z.2+k)=(true,letters (d^k*n)) := by
  have h := answer d p w
  unfold Outcome at h
  dsimp only
  split
  next b =>
    rw [if_pos b] at h
    intro k
    rw [Weave.Machine.advance]
    exact Track.empty_later _ _ h _
  next b =>
    rw [if_neg b] at h
    obtain ⟨n,l,e⟩ := h
    exact ⟨n,l,fun k => by rw [Weave.Machine.advance,e,grows]⟩

def halts (d : Nat) (p : Bool) (w : Word) := d == 0 || (classify d p w).1

theorem correct (d : Nat) (p : Bool) (w : Word) :
    Halts CTS.next CTS.halted (Weave.start (driver d).compile (p,w)) ↔
      halts d p w=true := by
  change Weave.Stops (driver d).compile (p,w) ↔ _
  have h := answer d p w
  rw [Track.shifted (driver d) _ (classify d p w).2,Weave.Machine.terminal]
  unfold Outcome at h
  split at h
  next b =>
    rw [halts,b,Bool.or_true]
    exact ⟨fun _ => rfl,fun _ => ⟨0,h⟩⟩
  next b =>
    obtain ⟨n,l,e⟩ := h
    rw [e]
    simp only [halts,Bool.or_eq_true,beq_iff_eq,b,Bool.false_eq_true,or_false]
    constructor
    · rintro ⟨k,t⟩
      rw [grows] at t
      have a : (letters (d^k*n)).length=0 := by rw [show letters _=[] from t];rfl
      rw [letters,width,show pair.length=2 from rfl] at a
      by_cases u : d=0
      · exact u
      have pos := Nat.mul_pos (Nat.pow_pos (show 0<d by omega) (n:=k)) l
      omega
    rintro rfl
    exact ⟨1,by rw [grows,Nat.pow_one,Nat.zero_mul];rfl⟩

theorem spool (p : Bool) (w : Word) :
    Halts CTS.next CTS.halted (Weave.start table (p,w)) ↔ (classify 2 p w).1=true :=
  correct 2 p w

end Rule30.TrackSpool.Settle
