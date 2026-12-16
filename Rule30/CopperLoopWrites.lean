import Rule30.CopperLoopRead
import Rule30.WatchHeadCanalNeedleReject

/-! An actual Binary write at each indicated high. The diagnostic
changing the contact cell suppresses every high-headed parse,
including all guarded reads, even at other addresses. -/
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

variable (n : Nat) (b : Bool)

def residue (j : Nat) :=
  false::(pairs (writes n-(j+1))++false::(flag b++pairs j))

theorem everyWrite (j : Nat) (l : j<writes n) :
    let c := sender n b
    let i := 3+2*j
    let t := stampTime n b i
    let v := residue n b j
    current n b i=second (true::v) ∧
    current n b (i+1)=first (v++token) ∧
    parse c 2 (c.row t) i (true::v)=true ∧
    (∀d,Move c [0,2] (c.row t) d ↔ d=Queue.Binary.cost program i true v) ∧
    t+Queue.Binary.cost program i true v=stampTime n b (i+1) := by
  let i := 3+2*j
  let v := residue n b j
  have h : current n b i=second (true::v) := by
    rw [writing n b j (by omega),show writes n-j=writes n-(j+1)+1 by omega,pairs]
    rfl
  have z : current n b (i+1)=first (v++token) := by
    rw [current,successor,←current,h]
    simp [CTS.next,CTS.initial,second,first,program]
  have aliveNow : live program (input n b) (i+1) :=
    fun a g => alive n b a (by unfold i at g;unfold count;omega)
  obtain ⟨_,u,k,_,mv,d,_⟩ := advance n b i aliveNow
  rw [h] at u
  have pos : Move (sender n b) [0,2] ((sender n b).row (stampTime n b i))
      (Queue.Binary.cost program i true v) := by
    refine ⟨i,true,v,u,?_⟩
    exact (Queue.Binary.duration _ (loaded n b) ..).symm
  have e := (mv _).mp pos
  rw [←e] at d mv
  exact ⟨h,z,u,mv,d⟩

theorem location :
    let c := sender n b
    c.tap (count n+1)+↑(date (setup n))=31 ∧
    c.row (epoch n) (c.tap (count n+1))=b :=
  raw3 (setup n) b _ _ (timing n)

def trial := edited (run (start (setup n) false) (date (setup n)))

theorem erased :
    let c := sender n false
    ∀k v, ¬parse c 2 (fun j => trial n (j+↑(date (setup n)))) k (true::v)=true := by
  let c := sender n false
  have e : c.E+epoch n=age (count n) (true::false::pairs (148+n)) := by
    have h := positiveAge n
    rw [show pairs (writes n)=true::false::pairs (148+n) by rw [show writes n=148+n+1 by unfold writes;omega,pairs]] at h
    exact h
  have g : c.tap (count n+1)+↑(date (setup n))=31 := (location n false).1
  apply Queue.Binary.noHead e
  constructor
  · change trial n (c.tap (count n+1)+↑(date (setup n)))≠c.row (epoch n) (c.tap (count n+1))
    rw [g,trial,edited,if_pos rfl]
    exact fun u => nomatch u.trans (location n false).2
  intro i l
  change trial n (i+↑(date (setup n)))=frame (start (setup n) false) (3*epoch n) i
  rw [trial,edited,if_neg (by omega),timing];rfl

end Rule30.Copper.Loop
