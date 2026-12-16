import Rule30.CopperLoopTime

/-! Every genuine command uses the Binary clock and the literal header.
At the first guarded read both the head and its guard are generated. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Queue.Binary (State parse Move)

def sender (n : Nat) (b : Bool) := clock3 (setup n) b (age 0 (input n b))

def Reads (c : Clock) (x : Row) :=
  ∃k w, k%2=0 ∧ parse c 2 x k (true::false::true::w)=true

theorem guardedRead {c : Clock} {s : CTS.Config program} {t : Nat} (h : State c s t) :
    guarded s ↔ Reads c (c.row t) := by
  obtain ⟨k,p,e,l⟩ := h
  rw [show (Queue.Fast.raw program).length=2 by decide] at l
  have f : (Queue.phase program (3*k)).val=k%2 := by unfold Queue.phase;simp [program]
  rw [guarded,p,f]
  constructor
  · rintro ⟨r,u⟩
    have a := List.take_append_drop 3 s.tape
    rw [u] at a
    exact ⟨k,s.tape.drop 3,r,(Queue.Binary.parsed c e l ..).mpr ⟨rfl,a⟩⟩
  rintro ⟨j,w,r,u⟩
  obtain ⟨rfl,g⟩ := (Queue.Binary.parsed c e l ..).mp u
  rw [←g];exact ⟨r,rfl⟩

variable (n : Nat) (b : Bool)

theorem loaded : Queue.Binary.Loaded (sender n b) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show Queue.Fast.raw program=token by decide]
  change (List.ofFn fun i : Fin 2 => start (setup n) b (roof (setup n)+↑i.val))=token
  simp [List.ofFn_succ,top,support (setup n) b (roof (setup n)+1) (by omega),token]

theorem advance (i : Nat) (l : live program (input n b) (i+1)) :
    let c := sender n b
    let u := stampTime n b i
    let s := current n b i
    State c s u ∧ parse c 2 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [0,2] (c.row u) d ↔ d=k) ∧
      u+k=stampTime n b (i+1) ∧ State c (CTS.next s) (u+k) := by
  have z := Queue.Binary.move (loaded n b) rfl l
  rw [show (Queue.Fast.raw program).length=2 by decide,
    show Queue.Fast.shape program=[0,2] by decide] at z
  exact z

theorem firstRead :
    let c := sender n false
    let t := epoch n
    let s := current n false (count n)
    s.tape=pairs (writes n) ∧
    State c s t ∧ parse c 2 (c.row t) (count n) (pairs (writes n))=true ∧
    Reads c (c.row t) ∧
    ∀ i<count n, ¬Reads c (c.row (stampTime n false i)) := by
  have h := advance n false (count n) (alive n false)
  dsimp only at h ⊢
  have y : (current n false (count n)).tape=pairs (writes n) := by rw [generated];rfl
  refine ⟨y,h.1,by rw [←y];exact h.2.1,(guardedRead h.1).mp (marked n),?_⟩
  intro i l r
  have a := advance n false i (fun j u => alive n false j (by omega))
  exact (beforeMark n false i l).2 ((guardedRead a.1).mpr r)

theorem rawMiss :
    let c := sender n true
    parse c 2 (c.row (epoch n)) (count n) (alt n)=true ∧
    ¬Reads c (c.row (epoch n)) ∧
    epoch n<stampTime n true (count n) := by
  let c := sender n true
  have e : c.E+epoch n=age (count n) (alt n) := negativeAge n
  have size : (alt n).length≤Queue.Binary.capacity c 2 (count n) := by
    rw [Queue.Binary.capacity,alt,List.length_cons,List.length_cons,sizePairs,count,writes]
    omega
  have g := Queue.Binary.parsed c e size
  refine ⟨(g ..).mpr ⟨rfl,rfl⟩,?_,later _⟩
  rintro ⟨k,w,_,h⟩
  have r := ((g k _).mp h).2
  exact Bool.false_ne_true (List.cons.inj r).1.symm

end Rule30.Copper.Loop
