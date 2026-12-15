import Rule30.CompassBellCrestGrowthBase

/-!
Before a mark, any extra returned 101 triples can be put after
the generated remainder. If the remainder ends cleanly, both
trajectories stay silent, though one can grow indefinitely.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies block)
open Ribbon (feed feedMore feedOne feedTwo)
open CTS (Config initial next)

def Match (q : Nat) (w v : Word) (f : Nat → Nat := id) :=
  (Safe q w ∧ Safe 0 v) ∨ ∃ i, Hit q w (3*i+1) ∧ Hit 0 v (3*f i+1)

variable {q n : Nat} {w v u y : Word} {f g : Nat → Nat}

theorem Match.shift (a : Trip q w 1 u) (b : Trip 0 v n y)
    (s : ∀ k, g (1+k)=n+f k) (h : Match q u y f) : Match q w v g := by
  rcases h with ⟨h,e⟩|⟨i,h,e⟩
  · exact Or.inl ⟨a.through h,b.through e⟩
  exact Or.inr ⟨_,a.hit h,by rw [s];exact b.hit e⟩

theorem Match.same (a : Trip q w 1 u) (b : Trip 0 v 1 y)
    (h : Match q u y) : Match q w v :=
  h.shift a b (fun _ => rfl)

theorem Match.start (a : Hit q w 1) (b : Hit 0 v 1) (s : f 0=0) :
    Match q w v f :=
  Or.inr ⟨0,a,by rw [s];exact b⟩

theorem front (q : Nat) (x : Bool) (w : Word) : Hit q (x::true::w) 1 := by
  refine ⟨?_,?_⟩
  · intro j h
    rw [show j=0 by omega]
    exact ⟨(by intro e;cases e),fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  cases x <;> exact ⟨rfl,rfl⟩

theorem singleton (q : Nat) : Hit q [true] 1 := by
  refine ⟨?_,⟨rfl,rfl⟩⟩
  intro j h
  rw [show j=0 by omega]
  exact ⟨(by intro e;cases e),fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩

private theorem emptyLater (s : Config (program q)) (z : s.tape=[]) (j : Nat) :
    ¬(target q).marked (iterateSource next s j) := by
  have p : next s=s := by rw [next,z]
  have r : iterateSource next s j=s := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterateSource,p,ih]
  rw [r];intro h
  have d := h.2
  rw [z] at d;contradiction

theorem safeNil (q : Nat) : Safe q [] := emptyLater (initial (program q) []) rfl

theorem safeZero (q : Nat) : Safe q [false] := by
  intro j
  cases j with
  | zero => exact fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)
  | succ j => exact emptyLater (next (initial (program q) [false])) rfl j

theorem safeZeros (q : Nat) : Safe q [false,false] := by
  intro j
  match j with
  | 0 => exact fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)
  | 1 => exact fun z => (by have : some false=some true := z.2;contradiction)
  | j+2 => exact emptyLater (next (next (initial (program q) [false,false]))) rfl j

theorem safeCopies (q m : Nat) : Safe q (copies m) := by
  cases m with
  | zero => exact safeNil q
  | succ m => exact fun j => (live q m j).2

theorem passed (q : Nat) (es : Word) (m : Nat) :
    Trip q (feed (true::false::es)++copies m) 1 (feed es++copies (m+q+1)) := by
  have h : Trip q (feed (true::false::es)++copies m) 1
      ((feed es++copies m)++copies (q+1)) := step3 q true true _
  rw [List.append_assoc,append,←Nat.add_assoc] at h
  exact h

private theorem lastOne (q m : Nat) : Hit q (true::copies m) 1 := by
  cases m with
  | zero => exact singleton q
  | succ m => exact front _ _ _

theorem generated (q : Nat) (es : Word) (m n : Nat) :
    Match q (feed es++copies m) (feed es++copies n) := by
  match es with
  | [] => exact Or.inl ⟨safeCopies q m,safeCopies 0 n⟩
  | [a] =>
    cases a with
    | false => exact Match.start (front _ _ _) (front _ _ _) rfl
    | true => exact Match.start (lastOne q m) (lastOne 0 n) rfl
  | false::b::es => exact Match.start (front _ _ _) (front _ _ _) rfl
  | true::true::es => exact Match.start (front _ _ _) (front _ _ _) rfl
  | true::false::es =>
    exact Match.same (passed q es m) (passed 0 es n) (generated q es _ _)

theorem tokens (q : Nat) (es : Word) : Match q (feed es) (feed es) := by
  simpa only [copies,List.append_nil] using generated q es 0 0

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
