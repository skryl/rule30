import Rule30.WatchHeadCanalTowClock

/-! The actual first successor of Bobbin chooses the direction.
The station and both exteriors are fixed for all installation
distances and every X/Y choice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
open Fast (Clock)
open Compass.Pulse (Word)
open Unison (bobbin)
open Quick.Seven.Library

variable (n : Nat) (u : Word)

theorem command :
    let c := clock n u
    let s := CTS.initial bobbin (Unison.input u)
    c.State s 0 ∧ c.parse (c.row 0) 0 (Unison.input u)=true ∧
    (∀d,c.RawMove (Fast.shape bobbin) (c.row 0) d ↔ d=3) ∧
    c.State (CTS.next s) 3 ∧ c.parse (c.row 3) 3 (Unison.tape u 1)=true := by
  dsimp only
  have a : (clock n u).E+0=Queue.launch 0 (Unison.input u) := rfl
  refine ⟨(clock n u).start rfl,((clock n u).parsed a ..).mpr ⟨rfl,rfl⟩,?_,
    ?_,((clock n u).parsed (Harbor.successor u) ..).mpr ⟨rfl,rfl⟩⟩
  · rw [Harbor.begins] at a
    intro d
    simpa [Queue.production,Queue.cost,Queue.body,Queue.skip] using
      (clock n u).rawMove (loaded n u) a d
  rw [Flare.Focus.started,Harbor.begins,Flare.Focus.step]
  simp only [Queue.production,Bool.false_eq_true,if_false,List.append_nil]
  exact ⟨3,rfl,by simpa only [Harbor.afterOne] using Harbor.successor u⟩

theorem stops :
    (¬∃d,(clock n u).RawMove (Fast.shape bobbin) ((clock n u).row 3) d) ↔
      Unison.tape u 1=[] := by
  rw [((clock n u).rawTransition (loaded n u) (command n u).2.2.2.1).1,Classical.not_not]
  rw [Harbor.afterOne,Harbor.begins,Flare.Focus.started,Flare.Focus.step]
  simp [CTS.halted,Queue.production,Flare.Focus.cfg]


set_option maxRecDepth 10000

theorem pinsAt :
    Packet.Has (run (source n u) 768) (port 768 n) 12
      (pins (u.head?==some false) u.head?.isSome) := by
  intro i hi
  have r := (raw n u).run 768 i
  rw [Ruler.frame] at r
  rw [show port 768 n+↑i=entry 768 n+↑i+↑(768:Nat) by unfold entry;omega,
    r]
  exact (show ∀i : Fin 12, (pins (u.head?==some false) u.head?.isSome).testBit i.val=
    (Watched.Control.Motion.Vault.Ray.walk (Harbor.fuel u.head?) 768).testBit i.val by
      generalize u.head?=v;rcases v with (_|(_|_)) <;> decide +kernel) ⟨i,hi⟩

theorem first :
    if Unison.tape u 1=[] then lead (board n u) (121108+8905*n)
    else ¬Steer.alarm.eventually (board n u) := by
  have v := genuine (pinsAt n u)
  rw [show arrives 768 n=121108+8905*n by change 768+(155+65*(1849+137*n))=_;omega] at v
  simp only [Harbor.empty,board]
  generalize u.head?=z at v ⊢
  rcases z with (_|(_|_)) <;> exact v

theorem alarm :
    Steer.alarm.eventually (board n u) ↔
    ¬∃d,(clock n u).RawMove (Fast.shape bobbin) ((clock n u).row 3) d := by
  rw [stops]
  have v := first n u
  split at v
  · rename_i h
    exact iff_of_true ⟨_,v.1⟩ h
  rename_i h
  exact iff_of_false v h

theorem physical :
    let c := clock n u
    Steer.alarm.eventually c.x ↔
      c.row 3 (c.tap 4)=false ∧ c.row 3 (c.tap 5)=false := by
  dsimp only
  change Steer.alarm.eventually (board n u) ↔
    run (board n u) 768 ((clock n u).tap 4+↑(768:Nat))=false ∧
    run (board n u) 768 ((clock n u).tap 5+↑(768:Nat))=false
  obtain ⟨p,q⟩ := (ready _ _ _ (pinsAt n u)).contacts
  rw [(positions n u).1,(positions n u).2,alarm,stops,Harbor.empty,board,p,q]
  rcases u.head? with (_|(_|_)) <;> decide

theorem restricted (m : Nat) :
    Steer.alarm.eventually (board n (List.replicate m true)) ↔
    ∃k,Unison.tape (List.replicate m true) k=[] := by
  rw [alarm,stops,←Harbor.restricted,Harbor.alarm,Harbor.stops]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
