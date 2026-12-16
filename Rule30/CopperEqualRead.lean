import Rule30.CopperEqualTime

/-! Both runs have the same three header symbols and physical tap.
On the quiet branch the raw age at the opportunity is four
modulo eight. No odd command can be parsed there. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass

open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs writes abundant snoc sizePairs flag)
open Pad (program first second)
open Queue.Binary (State parse Move)

def sender (n : Nat) (b : Bool) := clock (setup n) b (age 0 (input n b))
def Reads (c : Clock) (x : Row) :=
  ∃k w, k%2=1 ∧ parse c 3 x k (true::false::true::w)=true

theorem guardedRead {c : Clock} {s : CTS.Config program} {t : Nat} (h : State c s t) :
    guarded s ↔ Reads c (c.row t) := by
  obtain ⟨k,p,e,l⟩ := h
  rw [show (Queue.Fast.raw program).length=3 by decide] at l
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
  rw [Queue.Binary.Loaded,Queue.Binary.table,show Queue.Fast.raw program=[true,false,false] by decide]
  change (List.ofFn fun i : Fin 3 => start (setup n) b (roof (setup n)+↑i.val))=[true,false,false]
  simp [List.ofFn_succ,top,support (setup n) b (roof (setup n)+1) (by omega),
    support (setup n) b (roof (setup n)+2) (by omega)]

theorem advance (i : Nat) (l : live program (input n b) (i+1)) :
    let c := sender n b
    let u := strobe n b i
    let s := current n b i
    State c s u ∧ parse c 3 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [2,1] (c.row u) d ↔ d=k) ∧
      u+k=strobe n b (i+1) ∧ State c (CTS.next s) (u+k) := by
  have z := Queue.Binary.move (loaded n b) rfl l
  rw [show (Queue.Fast.raw program).length=3 by decide,
    show Queue.Fast.shape program=[2,1] by decide] at z
  exact z

theorem firstRead :
    let c := sender n false
    let t := epoch n
    let s := current n false (count n)
    s.tape=pairs (writes n) ∧
    State c s t ∧ parse c 3 (c.row t) (count n) (pairs (writes n))=true ∧
    Reads c (c.row t) ∧
    ∀ i<count n, ¬Reads c (c.row (strobe n false i)) := by
  have h := advance n false (count n) (alive n false)
  dsimp only at h ⊢
  have y : (current n false (count n)).tape=pairs (writes n) := by rw [generated];rfl
  refine ⟨y,h.1,by rw [←y];exact h.2.1,(guardedRead h.1).mp (marked n),?_⟩
  intro i l r
  have a := advance n false i (fun j u => alive n false j (by omega))
  exact (beforeMark n false i l).2 ((guardedRead a.1).mpr r)

theorem excludesOdd (k : Nat) (w : Word) (p : k%2=1) :
    let c := sender n true
    ¬parse c 3 (c.row (epoch n)) k w=true := by
  let c := sender n true
  have e : c.E+epoch n=age (count n) (pairs (writes n))+4 := by
    change age 0 (input n true)+_ = _
    rw [extraAge];have := positiveAge n;omega
  have u : 8∣age (count n) (pairs (writes n)) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3≤count n by unfold count;omega))
      (Queue.Binary.aligned ..)
  dsimp only
  intro r
  have m := (c.test (epoch n) (age k w) (Queue.Binary.bits c 3 k w)).mp r
  have d : 8∣2^Queue.Binary.bits c 3 k w :=
    Nat.pow_dvd_pow 2 (show 3≤Queue.Binary.bits c 3 k w by unfold Queue.Binary.bits;omega)
  have a : (c.E+epoch n)%8=age k w%8 := by
    rw [←Nat.mod_mod_of_dvd (c.E+epoch n) d,m,Nat.mod_mod_of_dvd _ d]
  rw [e] at a
  by_cases l : k<3
  · rw [show k=1 by omega,show age 1 w=2*(2*body w+5) from rfl] at a
    omega
  have z : 8∣age k w :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3≤k by omega)) (Queue.Binary.aligned ..)
  omega

theorem rawMiss :
    ¬Reads (sender n true) ((sender n true).row (epoch n)) ∧
    epoch n<strobe n true (count n) := by
  refine ⟨?_,later _⟩
  rintro ⟨k,w,p,h⟩
  exact excludesOdd n k _ p h

end Rule30.Copper.Equal
