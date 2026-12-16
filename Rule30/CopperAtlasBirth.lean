import Rule30.CopperAtlasScan

/-! First generation of the marker in the full logical tape. The first operand can write it three commands after the literal pass. The second can write it three commands later. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks mark markSize zeros)
open Duo (active negative)
set_option maxRecDepth 4096
open Flag (State scan scanned carries)
open Flag.State
theorem sweep {p : Program} {s : Config p} {k : Nat} (u : k=s.tape.length)
    (h : scan init (s.tape++(after s k).tape)≠bad) (i : Nat) (a : i≤k) :
    ¬carries (after s i).tape :=
  Flag.noCopy s k (by omega) (after s k).tape (by rw [u];simp [Siren.after]) h i a

theorem point {q : State} (h : safe q) : scan q (left true)≠bad := by
  rcases h with (rfl|rfl)|rfl <;> decide

theorem frameSafe {q : State} (h : safe q) : scan q (framed true true)≠bad := by
  rcases h with (rfl|rfl)|rfl <;> decide

variable (p : Program) (w : Word)

def birth (a : Bool) := cost p w+if a then 6 else 3

theorem cleanLeft (b : Bool) (i : Nat) (u : i≤cost p w+2) :
    ¬carries (current p w false b i).tape := by
  refine Flag.noCopy (start p w false b) (cost p w+2) ?_ (blocks (first p) w)
    ?_ (inputSafe p w false b).ne i u
  · change cost p w+2≤(input p w false b).length
    rw [length,index];omega
  change (current p w false b _).tape=(input p w false b).drop _++_
  rw [beforeLeft,input,←List.drop_drop,←literalSize,List.drop_left]
  rfl

theorem cleanRight (i : Nat) (u : i≤cost p w+5) :
    ¬carries (current p w true false i).tape := by
  refine Flag.noCopy (start p w true false) (cost p w+5) ?_
    (blocks (first p) w++left true) ?_ ?_ i u
  · change cost p w+5≤(input p w true false).length
    rw [length,index];omega
  · change (current p w true false _).tape=(input p w true false).drop _++_
    rw [beforeRight,input,←List.drop_drop,←literalSize,List.drop_left]
    rfl
  change scan init (input p w true false++(_++_))≠bad
  rw [←List.append_assoc,scanned]
  exact point (inputSafe p w true false)

theorem initialClean (i : Nat) (u : i≤index p w) :
    ¬carries (current p w true true i).tape := by
  refine sweep (s:=start p w true true) (length p w true true).symm ?_ i u
  change scan init (input p w true true++(current p w true true _).tape)≠bad
  rw [generated]
  change scan init (input p w true true++batch p w true true)≠bad
  rw [batch,←List.append_assoc,scanned]
  exact frameSafe (inputSafe p w true true)

theorem onset (a b : Bool) (h : active a b) :
    carries (current p w a b (birth p w a)).tape ∧
    ∀i<birth p w a, ¬carries (current p w a b i).tape := by
  cases a
  · rw [show birth p w false=cost p w+2+1 from rfl]
    refine ⟨?_,fun i u => cleanLeft p w b i (by omega)⟩
    rw [transition,beforeLeft]
    refine ⟨false::false::(!b)::b::blocks (first p) w,[],?_⟩
    change (CTS.next (cfg p 2 (true::false::false::(!b)::b::blocks (first p) w))).tape=_
    rw [step,if_pos rfl,slot _ _ (by decide),List.append_nil];rfl
  have f : b=false := by simpa [active] using h
  subst b
  rw [show birth p w true=cost p w+5+1 from rfl]
  refine ⟨?_,fun i u => cleanRight p w i (by omega)⟩
  rw [transition,beforeRight]
  refine ⟨false::(blocks (first p) w++left true),[],?_⟩
  change (CTS.next (cfg p 5 (true::false::(blocks (first p) w++left true)))).tape=_
  rw [step,if_pos rfl,slot _ _ (by decide),List.append_nil];rfl

end Rule30.Copper.Atlas
