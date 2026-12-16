import Rule30.CopperEqualRead

/-! The common second launch occurs at ordinary tick nine. The
optional zero changes the next real delay. Both branches then
execute every indicated write from their own moving rows. -/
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

variable (n : Nat) (b : Bool)

theorem costAt (i : Nat) (a : Bool) (v : Word) (l : i≤count n)
    (q : (current n b i).tape=a::v) :
    let c := sender n b
    let t := strobe n b i
    parse c 3 (c.row t) i (a::v)=true ∧
    (∀d,Move c [2,1] (c.row t) d ↔ d=Queue.Binary.cost program i a v) ∧
    t+Queue.Binary.cost program i a v=strobe n b (i+1) := by
  have aliveNow : live program (input n b) (i+1) :=
    fun j g => alive n b j (by omega)
  obtain ⟨_,u,k,_,mv,d,_⟩ := advance n b i aliveNow
  rw [q] at u
  have h : Move (sender n b) [2,1] ((sender n b).row (strobe n b i))
      (Queue.Binary.cost program i a v) := by
    refine ⟨i,a,v,u,?_⟩
    exact (Queue.Binary.duration _ (loaded n b) ..).symm
  have e := (mv _).mp h
  rw [←e] at d mv
  exact ⟨u,mv,d⟩

def suffix := pairs (writes n)++[false]

theorem common : strobe n b 1=3 := by
  have e := (costAt n b 0 false (b::suffix n) (Nat.zero_le _) rfl).2.2
  have z : strobe n b 0=0 := Nat.sub_self _
  rw [z,Nat.zero_add] at e
  rw [←e,Queue.Binary.cost,show body (Queue.Binary.emit program 0 false)=0 from rfl,
    Nat.mul_zero]
  rfl

theorem choice :
    let c := sender n b
    parse c 3 (c.row 3) 1 (b::suffix n)=true ∧
    (∀d,Move c [2,1] (c.row 3) d ↔ d=Queue.Binary.cost program 1 b (suffix n)) ∧
    3+Queue.Binary.cost program 1 b (suffix n)=strobe n b 2 ∧
    (current n b 2).tape=suffix n++flag b := by
  have e := costAt n b 1 b (suffix n) (by unfold count;omega) rfl
  dsimp only at e
  rw [common] at e
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  rw [firstChoice,suffix,List.append_assoc]
  rfl

theorem divergence : strobe n false 2=9 ∧ strobe n false 2<strobe n true 2 := by
  have a := (choice n false).2.2.1
  have z := (choice n true).2.2.1
  rw [Queue.Binary.cost,show body (Queue.Binary.emit program 1 false)=0 from rfl,Nat.mul_zero,
    show Queue.Binary.pop 1 false=6 from rfl] at a
  rw [Queue.Binary.cost,show body (Queue.Binary.emit program 1 true)=1 from rfl,
    show Queue.Binary.pop 1 true=2 from rfl] at z
  have g := Nat.pow_le_pow_right (show 0<(2:Nat) by decide)
    (show 2≤1+1+(suffix n).length by omega)
  omega

def residue (j : Nat) := false::(pairs (writes n-(j+1))++false::(flag b++pairs j))

theorem everyWrite (j : Nat) (l : j<writes n) :
    let c := sender n b
    let i := 2+2*j
    let t := strobe n b i
    let v := residue n b j
    current n b i=first (true::v) ∧
    current n b (i+1)=second (v++token) ∧
    parse c 3 (c.row t) i (true::v)=true ∧
    (∀d,Move c [2,1] (c.row t) d ↔ d=Queue.Binary.cost program i true v) ∧
    t+Queue.Binary.cost program i true v=strobe n b (i+1) := by
  let i := 2+2*j
  let v := residue n b j
  have h : current n b i=first (true::v) := by
    rw [writing n b j (by omega),show writes n-j=writes n-(j+1)+1 by omega,pairs]
    rfl
  have z : current n b (i+1)=second (v++token) := by
    rw [current,successor,←current,h]
    simp [CTS.next,CTS.initial,second,Pad.target,first,program,token]
  exact ⟨h,z,costAt n b i true v (by unfold i count;omega) (by rw [h];rfl)⟩

theorem tapValue :
    let c := sender n b
    c.tap (count n+1)+↑(date (setup n))=30 ∧ c.x (c.tap (count n+1))=b ∧
    c.row (epoch n) (c.tap (count n+1))=(b ^^ Loop.direct (count n)) :=
  location (setup n) b _ _ (timing n)

def trial := switched (readRow (setup n) false)

theorem erased :
    let c := sender n false
    ∀k v, ¬parse c 3 (fun j => trial n (j+↑(date (setup n)))) k (true::v)=true := by
  let c := sender n false
  have e : c.E+epoch n=age (count n) (true::false::pairs (148+n)) := by
    have h := positiveAge n
    rw [show pairs (writes n)=true::false::pairs (148+n) by
      rw [show writes n=148+n+1 by unfold writes;omega,pairs]] at h
    exact h
  have g : c.tap (count n+1)+↑(date (setup n))=30 := (tapValue n false).1
  apply Queue.Binary.noHead e
  constructor
  · change trial n (c.tap (count n+1)+↑(date (setup n)))≠c.row (epoch n) (c.tap (count n+1))
    rw [trial,switched,if_pos g]
    change _≠frame (start (setup n) false) (3*epoch n) _
    rw [frame,timing,readRow]
    exact (show ∀ x : Bool, (!x)≠x by decide) _
  intro i l
  change trial n (i+↑(date (setup n)))=frame (start (setup n) false) (3*epoch n) i
  rw [trial,switched,if_neg (by omega),timing];rfl

end Rule30.Copper.Equal
