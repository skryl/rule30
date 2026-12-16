import Rule30.CopperEchoSource

/-! Every low guard is an actual marker. No marker ever appears on a high orbit, including across all joins among arbitrary regenerated payloads. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
open Flag (State scan scanned carries)
open Flag.State
open Atlas (clean zerosClean kept sweep)
theorem cleanData (w : Word) (q : State) (g : Atlas.clean q) :
    Atlas.clean (scan q (encode w)) := by
  refine Atlas.kept (f:=symbol) (g:=Atlas.clean) ?_ w q g
  intro b u h
  cases b <;> rcases h with rfl|rfl <;> exact .inr rfl

theorem cleanBatch {p : Program} (s : Config p) (first a : Bool) (e : first=true ∨ a=true)
    (q : State) (g : Atlas.clean q) : Atlas.clean (scan q (batch s first a)) := by
  rw [batch,scanned]
  apply cleanData
  rw [guard,scanned]
  apply zerosClean
  rcases e with rfl|rfl
  · cases a <;> rcases g with rfl|rfl <;> exact .inr rfl
  cases first <;> rcases g with rfl|rfl <;> first | exact .inl rfl | exact .inr rfl

variable (p : Program) (w : Word)

theorem clearPass (n j : Nat) (l : j≤width (inner p w n)) :
    ¬carries (current p w true (index p w n+j)).tape := by
  rw [transition,checkpoint]
  refine sweep (widthEq _ _ _).symm ?_ _ l
  rw [generation,scanned]
  exact (cleanBatch _ _ _ (.inr rfl) _ (cleanBatch _ _ _ (.inr rfl) _ (.inl rfl))).ne

theorem never (i : Nat) : ¬carries (current p w true i).tape := by
  suffices ∀n, i≤index p w n → ¬carries (current p w true i).tape from this i (many p w i)
  intro n
  induction n with
  | zero =>
    intro l
    rw [index] at l
    rw [show i=0 by omega]
    exact Flag.clean (cleanBatch (CTS.initial p w) true true (.inl rfl) _ (.inl rfl)).ne
  | succ n ih =>
    intro l
    by_cases e : i≤index p w n
    · exact ih e
    rw [index] at l
    rw [show i=index p w n+(i-index p w n) by omega]
    exact clearPass p w n _ (by omega)

theorem low (n : Nat) :
    Flag.front (current p w false (index p w (n+1))).tape := by
  rw [checkpoint]
  exact ⟨true::false::(zeros (span p-6)++encode (inner p w (n+1)).tape),rfl⟩

theorem onset : carries (current p w false 3).tape ∧
    ∀i<3, ¬carries (current p w false i).tape := by
  refine ⟨?_,?_⟩
  · rw [show 3=index p w 0+3 from rfl,copied]
    let r := rest p true false (encode w)
    refine ⟨false::r, true::false::zeros (span p-6),?_⟩
    rw [List.append_assoc];rfl
  intro i g
  refine Flag.noCopy (start p w false) 2 ?_ [] ?_ ?_ i (by omega)
  · change 2≤(deck (CTS.initial p w) true false).tape.length
    rw [widthEq,width];have := large p;omega
  · change (current p w false (index p w 0+2)).tape=_
    rw [activeWrite,List.append_nil];rfl
  rw [List.append_nil]
  exact (cleanBatch (CTS.initial p w) true false (.inl rfl) _ (.inl rfl)).ne

theorem marker (a : Bool) :
    (∃i, carries (current p w a i).tape) ↔ a=false := by
  cases a
  · exact iff_of_true ⟨3,(onset p w).1⟩ rfl
  constructor
  · rintro ⟨i,h⟩;exact False.elim (never p w i h)
  intro h;contradiction

end Rule30.Copper.Echo
