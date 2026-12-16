import Rule30.CopperTwiceClock
import Rule30.WatchHeadCanalNeedleReject

/-! The low is on the tap of a genuine first marked head. Setting
just that cell high on a diagnostic copy excludes every marked
parse, at any address. The quiet comparison at the same time is a
raw miss. Its actual fourth command comes later. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live)
open Queue.Binary (Mark Move State age parse elapsed)
open Pulse (Word)

variable (q : Setup) (b : Bool)

def stamp (m : Nat) (v : Bool) := elapsed (program m) (input v)

theorem advance (i : Nat) (l : live (program q.m) (input b) (i+1)) :
    let c := sender q b
    let u := stamp q.m b i
    let s := current q.m b i
    State c s u ∧ parse c (length q.m) (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [length q.m,0] (c.row u) d ↔ d=k) ∧
      u+k=stamp q.m b (i+1) ∧ State c (CTS.next s) (u+k) := by
  have z := Queue.Binary.move (loaded q b) rfl l
  rw [rawProgram,count,shape] at z
  exact z

theorem location :
    let c := sender q b
    c.tap 4+↑(c.P*epoch q.m)=31 ∧ c.x (c.tap 4)=b ∧
    c.row (epoch q.m) (c.tap 4)=(!b) := by
  dsimp only
  rw [tap]
  change pin q.wait+↑(q.stride*epoch q.m)=31 ∧ start q.wait b (pin q.wait)=b ∧
    Ruler.frame (start q.wait b) (q.stride*epoch q.m) (pin q.wait)=_
  rw [q.atLaunch,Ruler.frame,show pin q.wait+↑(date q.wait)=31 by unfold pin;omega,signal]
  exact ⟨rfl,by rw [start,if_pos rfl],rfl⟩

theorem firstMarked :
    let c := sender q true
    let t := epoch q.m
    let s := current q.m true 3
    s.tape=generated q.m ∧ s.tape.head?=some true ∧
    State c s t ∧ parse c (length q.m) (c.row t) 3 (generated q.m)=true ∧
    Mark c [length q.m,0] 1 (c.row t) ∧
    ∀ i<3, ¬Queue.Binary.Report c [length q.m,0] 1 i 0 := by
  have h := advance q true 3 (valid q.m true)
  dsimp only at h ⊢
  rw [show stamp q.m true 3=epoch q.m from timer q.m] at h
  have y : (current q.m true 3).tape=generated q.m := by rw [twoWrites]; rfl
  refine ⟨y,by rw [y];rfl,h.1,by rw [←y];exact h.2.1,?_,?_⟩
  · have g := (Queue.Binary.marked _ (p:=target q.m) h.1).mp (generatedMark q.m)
    change Mark _ (Queue.Fast.shape (program q.m)) 1 _ at g
    rw [shape] at g
    exact g
  intro i l r
  have u := Queue.Binary.markedStep _ (p:=target q.m) (loaded q true)
    (Queue.Binary.start _ (p:=program q.m) (w:=input true) rfl) i
  change _ ↔ Queue.Binary.Report _ (Queue.Fast.shape (program q.m)) 1 _ _ at u
  rw [shape] at u
  exact (before q.m true i l).2 (u.mpr r)

theorem erased :
    let c := sender q true
    ¬Mark c [length q.m,0] 1 (fun i => edit q.wait (i+↑(date q.wait))) := by
  let c := sender q true
  have e : c.E+epoch q.m=age 3 (true::false::(zeros q.m++block q.m)) := positiveAge q.m
  apply Queue.Binary.noMark e
  have k : c.tap 4+↑(date q.wait)=31 := by rw [show c.tap 4=pin q.wait from tap q true,pin];omega
  constructor
  · change edit q.wait (c.tap 4+↑(date q.wait))≠c.row (epoch q.m) (c.tap 4)
    rw [k,edit,Queue.Tower.trial,if_pos rfl]
    exact fun a => nomatch a.trans (location q true).2.2
  intro i l
  change c.tap 4<i at l
  change edit q.wait (i+↑(date q.wait))=Ruler.frame (start q.wait true)
    (q.stride*epoch q.m) i
  rw [edit,Queue.Tower.trial,if_neg (by omega),q.atLaunch];rfl

end Rule30.Copper.Twice
