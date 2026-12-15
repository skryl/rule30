import Rule30.CompassBellCrestRibbonPairs

/-!
Handle all three alignments when the initially supplied word ends.
The alignment adjustment reads the length modulo three and at most
the first token. It uses no search for an exceptional pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare.Relay (program atStep round block)

def single (x : Bool) : Word := if x then [true] else []
def tokens (x z : Bool) : Word := single x ++ if z then [false] else []

def following : Word → Word
  | [] => []
  | true::es => es++[false]
  | false::es => true::es

def align : Nat → Word → Word
  | 0, es => es
  | 1, es => true::(es++[false])
  | _+2, es => following es

theorem triple (x z : Bool) (w : Word) :
    Triple (x::false::z::w) (w++feed (tokens x z)) := by
  cases z with
  | true => cases x <;> exact round _ _
  | false =>
    constructor
    · cases x <;> simp [atStep,Queue.Flare.Relay.start,CTS.initial,iterateSource,CTS.next,
        program,feed,tokens,single]
    intro j h
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
    · exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
    · cases x <;> exact ⟨(by intro e;cases e),fun z => (by have g : some false=some true := z.2;contradiction)⟩
    cases x <;> exact ⟨(by intro e;cases e),fun z => (by have g : (2:Nat)=1 := congrArg Fin.val z.1;omega)⟩

theorem double (x : Bool) (es : Word) :
    Triple (x::false::true::feed es) (feed ((es++single x)++[false])) := by
  rw [List.append_assoc,feedMore]
  exact triple x true _

theorem one (x : Bool) (es : Word) :
    Outcome (x::feed es) (pairs (align 1 (es++single x))) := by
  match es with
  | [] =>
    cases x with
    | false =>
      refine Or.inl ⟨safeZero,?_⟩
      change Clean [normal]
      rintro (_|j)
      · rfl
      exact clean j
    | true => exact hit singleton (by decide)
  | true::es =>
    change Outcome (x::true::feed es) (pairs (true::true::_))
    rw [pairs]
    exact hit (front _ _) (by decide)
  | false::es =>
    change Outcome (x::false::true::feed es) (pairs (true::false::_))
    rw [pairs]
    exact (double x es).shift (generated _)

theorem two (x y : Bool) (es : Word) :
    Outcome (x::y::feed es) ((y,true)::pairs (align 2 (es++single x))) := by
  cases y with
  | true => exact hit (front _ _) (by decide)
  | false =>
    match es with
    | [] =>
      cases x with
      | false => exact Or.inl ⟨safeZeros,by rintro (_|j);exact rfl;exact clean j⟩
      | true =>
        have q : Triple [true,false] (feed [false]) := by
          constructor
          · rfl
          intro j h
          rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
          · exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
          · exact ⟨(by intro e;cases e),fun z => (by have g : some false=some true := z.2;contradiction)⟩
          exact ⟨(by intro e;cases e),fun z => (by have g : (2:Nat)=1 := congrArg Fin.val z.1;omega)⟩
        exact q.shift (generated [false])
    | true::es => exact (double x es).shift (generated _)
    | false::es =>
      have q : Triple (x::false::false::true::feed es) (feed (true::(es++single x))) := by
        rw [feedOne,feedMore]
        have z := triple x false (true::feed es)
        rw [tokens,if_neg (by decide),List.append_nil] at z
        exact z
      exact q.shift (generated _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
