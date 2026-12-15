import Rule30.CompassBellCrestGrowthTail

/-!
The final partial input triple stays byte-for-byte unchanged.
Check which pending tokens form the next complete source triple,
including the case that it consumes a second-generation one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies)
open Ribbon (feed feedMore feedOne feedTwo)

theorem double (q : Nat) (x : Bool) (es : Word) :
    Trip q (x::false::true::feed es) 1 (feed (es++(left x++[false]))++copies q) := by
  rw [feedMore,List.append_assoc]
  have g : feed (left x++[false])++copies q=left x++right q true := by cases x <;> rfl
  rw [g]
  exact step3 q x true _

theorem mixed (q : Nat) (x : Bool) (es : Word) :
    Trip q (x::false::false::true::feed es) 1 (feed (true::(es++left x))) := by
  rw [feedOne,feedMore]
  have g : feed (left x)=left x++right q false := by cases x <;> rfl
  rw [g]
  exact step3 q x false _

theorem two (q : Nat) : Trip q [true,false] 1 (feed [false]++copies q) := by
  constructor
  · simp [state,iterateSource,CTS.initial,CTS.next,program,feed]
  intro j h
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro e;cases e),fun z => (by have g : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  · exact ⟨(by intro e;cases e),fun z => (by have g : some false=some true := z.2;contradiction)⟩
  exact ⟨(by intro e;cases e),fun z => (by have g : (2:Nat)=1 := congrArg Fin.val z.1;omega)⟩

theorem edgeOne (q : Nat) (x : Bool) (es : Word) :
    Match q (x::feed es) (x::feed es) := by
  match es with
  | [] =>
    cases x with
    | false => exact Or.inl ⟨safeZero q,safeZero 0⟩
    | true => exact Match.start (singleton _) (singleton _) rfl
  | true::es => exact Match.start (front _ _ _) (front _ _ _) rfl
  | false::es => exact Match.same (double q x es) (double 0 x es) (generated q _ _ _)

theorem edgeTwo (q : Nat) (x y : Bool) (es : Word) :
    Match q (x::y::feed es) (x::y::feed es) := by
  cases y with
  | true => exact Match.start (front _ _ _) (front _ _ _) rfl
  | false =>
    match es with
    | [] =>
      cases x with
      | false => exact Or.inl ⟨safeZeros q,safeZeros 0⟩
      | true => exact Match.same (two q) (two 0) (generated q _ _ _)
    | true::es => exact Match.same (double q x es) (double 0 x es) (generated q _ _ _)
    | false::es => exact Match.same (mixed q x es) (mixed 0 x es) (tokens q _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
