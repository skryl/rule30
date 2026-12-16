import Rule30.BobbinLacePortAll

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! At offset two the generated head a occupies q. At offset
three the b instruction uses it for both the actual next head
and a persistent discrepancy. These are different physical maps
controlled by independent letters. -/

def prior (u p : Pairs) := beginAt u ++ sweep p
def preload (a : Bool) := [loadQ false,loadQ false,loadQ a]

variable (z : Nat) (p v : Pairs) (a b : Bool)

theorem entrance (u : Pairs) :
    (prior u p).length=locate p u ∧ second (compute (prior u p) 0)=bad p := by
  rw [prior,List.length_append,beginLength,sweepLength,locate,add,scanned,initial,
    show second 0=false from rfl,Bool.false_or]
  exact ⟨rfl,rfl⟩

theorem pieces :
    let w := tag p v a b
    ∃ g,full w=(prior w p++preload a)++(compareQ b::g) := by
  let w := tag p v a b
  refine ⟨(tail (a,b)).map loadQ ++ sweep v ++ finishAt w ++ [Duet.send accept],?_⟩
  simp only [w,full,select,script,sequence,sweep,tag,prior,List.flatMap_append,
    List.flatMap_cons,actions,preload,List.append_assoc,List.cons_append,List.nil_append]

theorem crossing :
    let w := tag p v a b
    let t := locate p w
    q w z (t+2)=a ∧ r w z (t+2)=bad p ∧
    q w z (t+3)=((!a) && b) ∧ r w z (t+3)=(bad p || (a ^^ b)) := by
  let w := tag p v a b
  let f := prior w p++preload a
  obtain ⟨g,h⟩ := pieces p v a b
  have d : f.length=locate p w+2+1 := by
    rw [show f=prior w p++preload a from rfl,List.length_append,(entrance p w).1]
    rfl
  have s : compute f 0=pack a (bad p) := by
    simp only [f,preload,add,compute,loadQ,(parts _ _).2,(entrance p w).2]
  have c := atStep w z _ f _ h d
  rw [s,(parts _ _).1,(parts _ _).2] at c
  have l : (f++[compareQ b]).length=locate p w+3+1 := by rw [List.length_append,d];rfl
  have e := atStep w z _ _ g (by rw [List.append_assoc]; exact h) l
  simp only [add,s,compute,compareQ,(parts _ _).1,(parts _ _).2] at e
  exact ⟨c.1,c.2,e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
