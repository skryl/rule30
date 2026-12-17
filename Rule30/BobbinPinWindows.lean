import Rule30.BobbinPinMany

/-! Each selected tap is coded, recoverable at its later head, and unable to change the 01 verdict. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def tape (i : Nat) := line source (input true true) i
def actual (i : Nat) := run (row true true) (time true true i)

structure Stored (i k : Nat) : Prop where
  bit : (tape i)[k]?=some true
  outside : edge<site i k
  code : actual i (site i k)=(!baseline i ((tape i).take k))
  later : (tape (i+k)).head?=some true
  heard : actual (i+k) (site (i+k) 0)=(!baseline (i+k) [])
  altered : changed i k (time true true (i+k)) (site (i+k) 0)≠actual (i+k) (site (i+k) 0)
  erased : ∀ j v,¬Queue.Binary.parse (clock true true) (Queue.Fast.raw source).length
    (view (changed i k (time true true (i+k))) (time true true (i+k))) j (true::v)=true
  unable : ∀ n,¬Watched.alarm.fires (changed i k n)

theorem stored (p : 14≤i) (h : (tape i)[k]?=some true) (l : k+12≤(tape i).length) :
    Stored i k := by
  obtain ⟨g,e⟩ := List.getElem?_eq_some_iff.mp h
  have f := (List.take_append_drop k (tape i)).symm
  rw [List.drop_eq_getElem_cons g,e] at f
  have d : ((tape i).take k).length=k := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have a := tapBit (i:=i) (w:=(tape i).take k) (by omega) f
  rw [d,Bool.xor_true] at a
  have z := sweep (w:=input true true) (t:=i) f
  rw [d,List.cons_append] at z
  have u := tapBit (i:=i+k) (w:=[]) (d:=true) (by omega) z
  rw [Bool.xor_true] at u
  have r := transferred p l
  refine ⟨h,(east p l).2,a,?_,u,r.2,?_,r.1⟩
  · rw [tape,z];rfl
  intro n v
  have b := (Queue.Binary.reaches (c:=clock true true) rfl (forever (i+k))).2.1
  change (clock true true).E+elapsed true true (i+k)=age (i+k) (line source (input true true) (i+k)) at b
  rw [z] at b
  have w := arrives (show i≤i+k by omega)
  rw [Nat.add_sub_cancel_left,seen] at w
  exact Queue.Binary.noHead b w n v

theorem windows (m T : Nat) :
    ∃ i,14≤i ∧ T<time true true i ∧
      ∃ f : Fin m → Nat,(∀ j k,j≠k → site i (f j)≠site i (f k)) ∧
        ∀ j,Stored i (f j) := by
  obtain ⟨i,p,t,f,q,r⟩ := many m T
  exact ⟨i,p,t,f,fun j k e => apart (fun h => e (q j k h)),fun j => stored p (r j).1 (r j).2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
