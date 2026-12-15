import Rule30.CompassBellCrestRibbonBase

/-!
A true token represents the one-bit appendant and a false token the
two-bit appendant. Feed is used only to prove the source semantics.
The physical operands come directly from consecutive pairs of tokens.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare.Relay (copies round block live back)

def feed (es : Word) : Word :=
  es.flatMap fun b => if b then [true] else [false,true]

def pairs : Word → Slots
  | [] => []
  | [a] => [(true,a)]
  | a::b::es => (b,a)::pairs es

theorem feedMore (es fs : Word) : feed (es++fs)=feed es++feed fs := by
  simp [feed]

theorem feedOne (es : Word) : feed (true::es)=true::feed es := rfl
theorem feedTwo (es : Word) : feed (false::es)=false::true::feed es := rfl

theorem passed (es : Word) (m : Nat) :
    Triple (feed (true::false::es)++copies m) (feed es++copies (m+1)) := by
  have h : Triple (block true++(feed es++copies m)) ((feed es++copies m)++block true) :=
    round true _
  rw [List.append_assoc,back] at h
  exact h

theorem comparePairs (es : Word) (m : Nat) : Outcome (feed es++copies m) (pairs es) := by
  match es with
  | [] =>
    change Outcome (copies m) []
    cases m with
    | zero => exact Or.inl ⟨safeNil,clean⟩
    | succ m => exact quiet (live m) clean
  | [a] =>
    cases a with
    | false => exact hit (front false (copies m)) (by decide)
    | true =>
      cases m with
      | zero => exact hit singleton (by decide)
      | succ m => exact hit (front true (false::true::copies m)) (by decide)
  | false::b::es =>
    exact hit (front false (feed (b::es)++copies m)) (by cases b <;> decide)
  | true::true::es =>
    exact hit (front true (feed es++copies m)) (by decide)
  | true::false::es =>
    exact (passed es m).shift (comparePairs es (m+1))

theorem generated (es : Word) : Outcome (feed es) (pairs es) := by
  simpa only [copies,List.append_nil] using comparePairs es 0

theorem pairCount (es : Word) : (pairs es).length=(es.length+1)/2 := by
  match es with
  | [] => rfl
  | [a] => cases a <;> rfl
  | a::b::es =>
    rw [pairs,List.length_cons,pairCount es,List.length_cons,List.length_cons]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
