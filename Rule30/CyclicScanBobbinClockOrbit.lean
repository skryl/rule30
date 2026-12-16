import Rule30.CyclicScanBobbinClockCore

/-! Each finite binary seed runs forever. Across an arbitrary seven-generation lap, the write cursor changes after each generation and the carrier has a constant number of copies. The exact lag is 1190n+850 original cyclic-tag commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clock42
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def seed (n : Nat) := [false,false] ++ children (spool 6 n)

theorem initialized (n : Nat) : scan 0 (seed n)=wheel n 0 := by
  rw [seed,scan.append]
  exact moves n 6

theorem add (n : Nat) (i : Step) (k : Nat) :
    turns (wheel n i) k=wheel n (i+⟨k%7,by omega⟩) := by
  induction k with
  | zero =>
    have a : i+⟨0%7,by decide⟩=i := by decide +revert
    rw [turns,a]
  | succ k ih =>
    rw [turns,ih,moves]
    congr 1
    apply Fin.ext
    change ((i.val+k%7)%7+1)%7=(i.val+(k+1)%7)%7
    omega

theorem complete (n m : Nat) (i : Step) :
    read (seed n) (stamp (seed n) (7*m+i.val))=wheel n i := by
  rw [exact,initialized,add]
  have h : (0:Step)+⟨(7*m+i.val)%7,by omega⟩=i := by
    apply Fin.ext
    change (0+(7*m+i.val)%7)%7=i.val
    omega
  rw [h]

theorem advanced (n m : Nat) (i : Step) :
    line source (seed n) (stamp (seed n) (7*m+i.val+1))=children (spool i n) := by
  rw [stamp,produced,complete]
  rfl

theorem period (n m : Nat) (i : Step) :
    stamp (seed n) (7*m+i.val+1+1)=stamp (seed n) (7*m+i.val+1)+(170*n+width i) := by
  rw [stamp,advanced,(sizes n i).2]

theorem lap (n m : Nat) :
    stamp (seed n) (7*(m+1)+1)=stamp (seed n) (7*m+1)+(1190*n+850) := by
  rw [Nat.mul_succ,show 7*m+7+1=7*m+8 by omega]
  have a0 : stamp (seed n) (7*m+2)=stamp (seed n) (7*m+1)+(170*n+124) :=
    period n m 0
  have a1 : stamp (seed n) (7*m+3)=stamp (seed n) (7*m+2)+(170*n+123) :=
    period n m 1
  have a2 : stamp (seed n) (7*m+4)=stamp (seed n) (7*m+3)+(170*n+114) :=
    period n m 2
  have a3 : stamp (seed n) (7*m+5)=stamp (seed n) (7*m+4)+(170*n+126) :=
    period n m 3
  have a4 : stamp (seed n) (7*m+6)=stamp (seed n) (7*m+5)+(170*n+126) :=
    period n m 4
  have a5 : stamp (seed n) (7*m+7)=stamp (seed n) (7*m+6)+(170*n+119) :=
    period n m 5
  have a6 : stamp (seed n) (7*m+8)=stamp (seed n) (7*m+7)+(170*n+118) :=
    period n m 6
  omega

theorem running (n : Nat) : ¬drains (wheel n 0) := by
  rintro ⟨k,h⟩
  rw [add] at h
  have l (i : Step) : (spool i n).length>0 := by
    have g := (measures i).2.2.2.2.2.1
    rw [(sizes n i).1]
    omega
  exact (List.ne_nil_of_length_pos (l _)) h

theorem forever (n t : Nat) : line source (seed n) t≠[] := by
  intro h
  have e := (halt (seed n)).mp ⟨t,h⟩
  rw [initialized] at e
  exact running n e

end Rule30.ForwardLoom.Bobbin.Fifo.Clock42
