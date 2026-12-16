import Rule30.CopperGuardMeetBoard

/-!
Both inputs reach the sender on a genuine generated command, at
the same tick and site. Flipping its bit excludes every parse
with the original head, at every rank.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Binary (State Move parse age)
open Queue.Flare.Focus.Path (live successor)
open Ruler (frame)
open Pulse (Word)

variable (b : Bool)

theorem advance (i : Nat) (l : live program (input b) (i+1)) :
    let c := sender b
    let t := stamp b i
    let s := current b i
    State c s t ∧ parse c 4 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [2,0,2] (c.row t) d ↔ d=k) ∧
      t+k=stamp b (i+1) ∧ State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (loaded b) rfl l
  rw [show (Queue.Fast.raw program).length=4 by decide,
    show Queue.Fast.shape program=[2,0,2] by decide] at z
  exact z

theorem atTime (i : Int) : (sender b).row 111 i=run (start b) 444 (i+↑(444:Nat)) := by
  rw [Queue.Fast.Clock.row,Ruler.frame,show (sender b).P=4 from rfl,show 4*111=444 from rfl]
  rfl

theorem position : pin+↑(444:Nat)=31 := by decide

theorem command :
    let c := sender b
    State c (current b 3) 111 ∧ parse c 4 (c.row 111) 3 [b,true]=true ∧
    c.tap 4+↑(c.P*111)=31 ∧ c.x (c.tap 4)=b ∧ c.row 111 (c.tap 4)=b ∧
    (∀ d, Move c [2,0,2] (c.row 111) d ↔ d=if b then 392 else 24) := by
  obtain ⟨s,p,k,_,u,v,_⟩ := advance b 3 (lives _ _ (Or.inr (by decide)))
  rw [(common b).2.2.2] at s p u v
  rw [generated] at p
  have l : stamp b 4=(if b then 503 else 135) := by cases b <;> decide +kernel
  rw [l] at v
  have m : k=(if b then 392 else 24) := by cases b <;> simp at v ⊢ <;> omega
  rw [m] at u
  refine ⟨s,p,?_,?_,?_,u⟩
  · rw [tap,show (sender b).P=4 from rfl,show 4*111=444 from rfl,position]
  · rw [tap]
    change start b pin=_
    rw [start,if_pos rfl]
  rw [tap,atTime,position,polarity]

theorem extinguished :
    let c := sender false
    State c (current false 5) 151 ∧ parse c 4 (c.row 151) 5 []=true := by
  obtain ⟨_,_,k,_,_,u,v⟩ := advance false 4 active
  rw [u,show stamp false 5=151 from rfl,←show current false 5=CTS.next (current false 4)
      from successor ..] at v
  refine ⟨v,?_⟩
  apply (Queue.Binary.parsed _ (j:=5) (u:=[]) (n:=151) (by rfl) (Nat.zero_le _) ..).mpr
  exact ⟨rfl,rfl⟩

def edit := Queue.Tower.trial (run (start b) 444) 31 (!b)

theorem erased (k : Nat) (w : Word) :
    ¬parse (sender b) 4 (fun i => edit b (i+↑(444:Nat))) k (b::w)=true := by
  have e : (sender b).E+111=age 3 [b,true] := by cases b <;> rfl
  apply Queue.Binary.noHead e
  rw [tap]
  constructor
  · change edit b (pin+↑(444:Nat))≠(sender b).row 111 pin
    rw [atTime,position]
    rw [edit,Queue.Tower.trial,if_pos rfl,polarity]
    cases b <;> decide
  intro i l
  change edit b (i+↑(444:Nat))=(sender b).row 111 i
  rw [edit,Queue.Tower.trial,if_neg (by unfold pin at l;omega),atTime]

end Rule30.Copper.GuardMeet
