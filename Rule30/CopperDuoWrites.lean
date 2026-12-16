import Rule30.CopperDuoRead

/-! Every input pair really writes its two-bit appendant from the moving clock. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

open Queue.Binary (State parse Move)
variable (n : Nat) (a b : Bool)

theorem costAt (i : Nat) (c₀ : Bool) (v : Word) (l : i≤count n)
    (q : (current n a b i).tape=c₀::v) :
    let c := sender n a b
    let t := strobe n a b i
    parse c 3 (c.row t) i (c₀::v)=true ∧
    (∀d,Move c [2,1] (c.row t) d ↔ d=Queue.Binary.cost program i c₀ v) ∧
    t+Queue.Binary.cost program i c₀ v=strobe n a b (i+1) := by
  have aliveNow : live program (input n a b) (i+1) :=
    fun j g => alive n a b j (by omega)
  obtain ⟨_,u,k,_,mv,d,_⟩ := advance n a b i aliveNow
  rw [q] at u
  have h : Move (sender n a b) [2,1] ((sender n a b).row (strobe n a b i))
      (Queue.Binary.cost program i c₀ v) := by
    refine ⟨i,c₀,v,u,?_⟩
    exact (Queue.Binary.duration _ (loaded n a b) ..).symm
  have e := (mv _).mp h
  rw [←e] at d mv
  exact ⟨u,mv,d⟩

def residue (j : Nat) :=
  false::(pairs (repeats n-(j+1))++false::a::b::false::false::pairs j)

theorem everyWrite (j : Nat) (l : j<repeats n) :
    let c := sender n a b
    let i := 4+2*j
    let t := strobe n a b i
    let v := residue n a b j
    current n a b i=first (true::v) ∧
    current n a b (i+1)=second (v++token) ∧
    parse c 3 (c.row t) i (true::v)=true ∧
    (∀d,Move c [2,1] (c.row t) d ↔ d=Queue.Binary.cost program i true v) ∧
    t+Queue.Binary.cost program i true v=strobe n a b (i+1) := by
  let i := 4+2*j
  let v := residue n a b j
  have h : current n a b i=first (true::v) := by
    rw [writing n a b j (by omega),show repeats n-j=repeats n-(j+1)+1 by omega,pairs]
    rfl
  have z : current n a b (i+1)=second (v++token) := by
    rw [current,successor,←current,h]
    simp [CTS.next,CTS.initial,second,Pad.target,first,program,token]
  exact ⟨h,z,costAt n a b i true v (by unfold i count;omega) (by rw [h];rfl)⟩

end Rule30.Copper.Duo
