import Rule30.BobbinLogicTailPrimeEpochSwitchStripWord

/-! Reverse one tick without knowing the old width or the west
boundary position. Two alternating pairs suffice for every word. -/
namespace Rule30.WriteChain.Strip

def recover (a : Bool) : Word → Bool × Word
  | [] => (a,[])
  | b::w =>
    let p := recover b w
    (localRule a p.1 (atBit p.2 0),p.1::p.2)

def inverseRaw (w : Word) := (recover false (true::false::true::w)).2

def back (w : Word) := trim (inverseRaw w)

theorem recovered (a : Bool) (w : Word) :
    raw (recover a w).1 (recover a w).2=a::w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [recover]
    dsimp only
    rw [raw,ih]
    simp [localRule]

theorem restored (w : Word) : raw true (inverseRaw w)=pad 2 w := by
  have h : (recover false (true::false::true::w)).1=true := by
    cases w with
    | nil => rfl
    | cons x w =>
      simp only [recover,atBit]
      cases (recover x w).1 <;> cases (atBit (recover x w).2 0) <;> rfl
  rw [inverseRaw]
  conv => lhs;arg 1;rw [←h]
  exact recovered _ _

theorem tick_trim (w : Word) : tick (trim w)=tick w := by
  conv => rhs;arg 1;rw [←join w]
  rw [tick,tick,across,unpad]

theorem nextBack (w : Word) : tick (back w)=trim w := by
  rw [back,tick_trim,tick,restored,unpad]

theorem backNext {w : Word} (h : normal w) : back (tick w)=w :=
  injective (clean _) h ((nextBack _).trans (clean (raw true w)))

theorem Final.before {u v : Bool} {w : Word} (h : Final v (raw u w)) :
    Final u w := by
  induction w generalizing u v with
  | nil => exact h
  | cons x w ih =>
    rw [raw,Final] at h
    exact ih h

theorem Final.back_high {w : Word} (h : Final true w) : Final true (back w) := by
  apply Final.trim_high
  apply Final.before (v:=true)
  rw [restored]
  exact h

theorem cap {w : Word} (h : normal w) : skip w≤2 := by
  have a : pad (skip w) (tick w)=raw true w := join _
  have b : pad 2 (tick w)=raw true (inverseRaw (tick w)) := (restored _).symm
  have c : (inverseRaw (tick w)).length ≥ w.length := by
    have p := congrArg List.length (join (inverseRaw (tick w)))
    rw [padSize] at p
    have z : trim (inverseRaw (tick w))=w := backNext h
    rw [z] at p
    omega
  have p := congrArg List.length a
  have q := congrArg List.length b
  rw [padSize,rawSize] at p q
  omega

def rewind : Word → Nat → Word
  | w,0 => w
  | w,n+1 => rewind (back w) n

theorem roundTrip {w : Word} (h : normal w) (n : Nat) : rewind (evolve w n) n=w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rewind,evolve,backNext (h.always _),ih]

end Rule30.WriteChain.Strip
