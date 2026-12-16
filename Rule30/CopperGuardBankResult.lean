import Rule30.CopperGuardBankSim

/-!
Finite programmable lookup. The address i is represented by i
complete five-cell blocks followed by a one. The requested table
entry first appears at the head at command 5i+1. Every address of
one table exposes its generated decision to the same Rule 30 cell
at the same tick. The input set is finite for each program.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Watched (alarm)

def request (t : Word) (i : Nat) := input (t.take i)
def orbit (t : Word) (i : Nat) := (encoding t).row (request t i)
def source (t : Word) (i : Nat) := CTS.initial (program t) (request t i)

variable {t : Word} {i : Nat} (h : i<t.length)
include h

theorem splitAt : t=t.take i++t[i]::t.drop (i+1) := by
  rw [←List.drop_eq_getElem_cons h,List.take_append_drop]

theorem address : (request t i).length=5*i+1 := by
  rw [request,size,index,finish,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]

theorem firstGeneration :
    let w := request t i
    let c := sender t w
    let j := 5*i+1
    let s := current t (t.take i) j
    w.length=j ∧ time t (t.take i) j=tick t ∧
    s.tape=output t[i] (t.drop (i+1)) ∧
    Queue.Binary.parse c (span t) (c.row (delay t)) j s.tape=true ∧
    c.row (delay t) (c.tap (j+1))=t[i] ∧
    run (orbit t i) (tick t) (origin t)=t[i] := by
  have e := splitAt h
  refine ⟨address h,?_,?_,?_,?_,raw e⟩
  all_goals rw [←show index (t.take i)=5*i+1 from (size _).symm.trans (address h)]
  · rw [time,sync e];rfl
  · rw [generated e];rfl
  · rw [generated e];exact (event e).1
  exact actual e

theorem secondGeneration :
    let s := current t (t.take i) (finish t)
    let a := stamp t (t.take i) (finish t)
    let c := sender t (request t i)
    ∃ w, s.tape=t[i]::w ∧ Queue.Binary.parse c (span t) (c.row a) (finish t) s.tape=true ∧
      tick t<period t*a := by
  have e := splitAt h
  obtain ⟨_,_,p,l⟩ := event e
  rw [time,time,sync e] at l
  dsimp only
  rw [regrown e]
  obtain ⟨w,v⟩ : ∃ w, packet t[i] (t.drop (i+1))=t[i]::w := by
    cases t[i] <;> exact ⟨_,rfl⟩
  exact ⟨w,v,p,l⟩

theorem result :
    (simulation t).Rel (source t i) (orbit t i) ∧
    (Halts CTS.next CTS.halted (source t i) ↔ t[i]=false) ∧
    (alarm.eventually (orbit t i) ↔ Halts CTS.next CTS.halted (source t i)) ∧
    (alarm.fires (run (orbit t i) (due t)) ↔ t[i]=false) ∧
    (∀ j<due t, ¬alarm.fires (run (orbit t i) j)) ∧
    (t[i]=true → ∀ j, ¬alarm.fires (run (orbit t i) j)) ∧
    ((∃ j, alarm.fires (edited t (t.take i) j)) ↔ t[i]=true) := by
  have e := splitAt h
  refine ⟨begins e,stops e,(correct e).symm,?_⟩
  rw [orbit,request,row e]
  cases v : t[i] <;> rw [v] at e
  · exact ⟨iff_of_true (firstReport e).1 rfl,(firstReport e).2,by simp,
      iff_of_false (fun ⟨j,l⟩ => veto e j l) (by decide)⟩
  exact ⟨iff_of_false (never e _) (by decide),fun j _ => never e j,fun _ => never e,
    iff_of_true ⟨due t,(ignite e).1⟩ rfl⟩

omit h

theorem programmable {m : Nat} (f : Fin m → Bool) (i : Fin m) :
    let a := List.ofFn f
    let z := orbit a i.val
    run z (tick a) (origin a)=f i ∧
    (alarm.eventually z ↔ f i=false) ∧
    (alarm.fires (run z (due a)) ↔ f i=false) ∧
    (∀ j<due a, ¬alarm.fires (run z j)) := by
  have p : i.val<(List.ofFn f).length := by rw [List.length_ofFn];exact i.isLt
  have u := (firstGeneration p).2.2.2.2.2
  have g := result p
  rw [List.getElem_ofFn] at u g
  exact ⟨u,g.2.2.1.trans g.2.1,g.2.2.2.1,g.2.2.2.2.1⟩

end Rule30.Copper.GuardBank
