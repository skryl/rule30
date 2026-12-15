import Rule30.ForwardLoomForgeDirect
import Rule30.ForwardLoomForgePackets

/-! The delayed report is the second command on an actual
generated 01. Its second digit reaches the detector one tick before
the match. During the preceding 01 read the first digit is low. -/
namespace Rule30.ForwardLoom.Forge

variable {w : Word} {i : Nat}

theorem written (g : Target w i) :
    marked (epoch w (if slot i then i else child w i)) := by
  split
  · rename_i h
    rw [marked,present _ _ _ g.1,h]
    rfl
  rename_i h
  apply born g.1
  obtain ⟨_,q⟩ := g
  simp [slot] at h
  omega

variable (h : Late w i)
include h

theorem Late.source :
    let c := epoch w (child w i-1)
    emitted (epoch w i)=[false,true] ∧
    c.tape.take 2=[false,true] ∧ emitted c=[] ∧
    marked (epoch w (child w i)) := by
  dsimp only
  refine ⟨?_,?_,?_,born h.1 h.2.2⟩
  · rw [present _ _ _ h.1]
    simp [slot,h.2.1,issue]
  all_goals
    have e := fragments h.1
    rw [List.append_assoc] at e
    have r : epoch w (child w i-1)=
        iterateSource CTS.next (epoch w w.length) (jobs 0 (w.take i)).length := by
      rw [child,Nat.add_sub_cancel,epoch,add]
      rfl
    rw [r,done,e,pass,show slot i=false by simp [slot,h.2.1]]
    rfl

theorem Late.receiver :
    let x := run (board w) (period*(w.length+i)+9)
    let y := run x 57
    let z := run y 1
    x (-64)=false ∧ x (-58)=true ∧ decode x (-64)=[false,true] ∧
    y (-1)=true ∧ y 0=false ∧ y 1=false ∧
    z (-1)=true ∧ z 0=true ∧ alarm.fires z := by
  have a : line w (↑(w.length+i:Nat)-0)=relay true := by
    rw [show ↑(w.length+i:Nat)-0=↑i- -↑w.length by omega,h.lane];rfl
  have q := send (s:=line w) (k:=w.length+i) (p:=0) a
  have r := arrives (s:=line w) (k:=w.length+i) (p:=0) a
  dsimp only
  rw [←run_add,←run_add,
    show period*(w.length+i)+9+57=period*(w.length+i)+66 by omega]
  refine ⟨q.1,q.2.2.1,q.2.2.2,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2,?_⟩
  rw [sound]
  exact ⟨i,h.date.symm,h.target⟩

end Rule30.ForwardLoom.Forge
