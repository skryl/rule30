import Rule30.CopperDuoTime

/-! The same physical strobe parses the four actual guarded launch words. -/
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
def sender (n : Nat) (a b : Bool) :=
  clock (setup n) a b (scale n).odd (age 0 (input n a b))
def Reads (c : Clock) (x : Row) :=
  ∃k w, k%2=1 ∧ guard w ∧ parse c 3 x k w=true

theorem guardedRead {c : Clock} {s : CTS.Config program} {t : Nat} (h : State c s t) :
    guarded s ↔ Reads c (c.row t) := by
  obtain ⟨k,p,e,l⟩ := h
  rw [show (Queue.Fast.raw program).length=3 by decide] at l
  have f : (Queue.phase program (3*k)).val=k%2 := by unfold Queue.phase;simp [program]
  rw [guarded,p,f]
  constructor
  · rintro ⟨r,u⟩
    exact ⟨k,s.tape,r,u,(Queue.Binary.parsed c e l ..).mpr ⟨rfl,rfl⟩⟩
  rintro ⟨j,w,r,u,m⟩
  obtain ⟨rfl,rfl⟩ := (Queue.Binary.parsed c e l ..).mp m
  exact ⟨r,u⟩

variable (n : Nat) (a b : Bool)

theorem loaded : Queue.Binary.Loaded (sender n a b) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show Queue.Fast.raw program=[true,false,false] by decide]
  change (List.ofFn fun i : Fin 3 => launch (setup n) a b (roof (setup n)+1+↑i.val))=[true,false,false]
  simp [List.ofFn_succ,crown,east (setup n) a b (roof (setup n)+1+1) (by omega),
    east (setup n) a b (roof (setup n)+1+2) (by omega)]

theorem advance (i : Nat) (l : live program (input n a b) (i+1)) :
    let c := sender n a b
    let u := strobe n a b i
    let s := current n a b i
    State c s u ∧ parse c 3 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [2,1] (c.row u) d ↔ d=k) ∧
      u+k=strobe n a b (i+1) ∧ State c (CTS.next s) (u+k) := by
  have z := Queue.Binary.move (loaded n a b) rfl l
  rw [show (Queue.Fast.raw program).length=3 by decide,
    show Queue.Fast.shape program=[2,1] by decide] at z
  exact z

theorem firstRead :
    let c := sender n a b
    let t := epoch n
    let s := current n a b (count n)
    s.tape=rest n a b ∧
    State c s t ∧ parse c 3 (c.row t) (count n) (rest n a b)=true ∧
    (Reads c (c.row t) ↔ active a b) ∧
    ∀ i<count n, ¬Reads c (c.row (strobe n a b i)) := by
  have h := advance n a b (count n) (alive n a b)
  dsimp only at h ⊢
  rw [common _ _ _ _ (Nat.le_refl _)] at h
  have y : (current n a b (count n)).tape=rest n a b := by rw [generated];rfl
  refine ⟨y,h.1,by rw [←y];exact h.2.1,
    (guardedRead h.1).symm.trans (marked _ _ _),?_⟩
  intro i l r
  have v := advance n a b i (fun j u => alive n a b j (by omega))
  exact (beforeMark n a b i l).2 ((guardedRead v.1).mpr r)

theorem neverRead (i : Nat) :
    let c := sender n true true
    ¬Reads c (c.row (strobe n true true i)) := by
  have h := advance n true true i (fun j _ => productive n j)
  exact fun g => (continuing n i).2 ((guardedRead h.1).mpr g)

end Rule30.Copper.Duo
