import Rule30.DoubleRelayBobbinShiftRun

/-! Change one zero at the head of the marker to a high. At an even
visit that single extra command appends a fresh group of X records.
All other commands are ordinary cyclic tag steps, including the next
visit and all later visits. -/
namespace Rule30.DoubleRelay.Bobbin.Shift
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word)
open Code (passBy)
set_option Elab.async false

def marked (s : State) : Word :=
  [true,!s.pc,false,s.pc,false,false,false,false] ++ copies Y s.y
def changed (c : Control) (s : State) :=
  atPhase c (low s.x) (marked s++copies X (made c s.x))
def recover (c : Control) (s : State) : State :=
  let z := turn c s
  { z with x := z.x+(if low s.x then 0 else c.gain+1) }
def remainder (s : State) := 8+8*s.y

theorem single (c : Control) (s : State) (k : Nat) :
    let ordinary := iterateSource CTS.next (start c s) (visit c s k)
    let edited := changed c (state c s k)
    ordinary.phase=edited.phase ∧ ∃v,ordinary.tape=false::v ∧ edited.tape=true::v := by
  dsimp only
  rw [gate]
  exact ⟨rfl,_,rfl,rfl⟩

theorem trigger (c : Control) (s : State) :
    Writes c (changed c s) 0 (if low s.x then [] else copies X (c.gain+1)) := by
  rw [Writes,changed]
  cases h : low s.x <;> exact ⟨_,rfl,rfl⟩

theorem extra (c : Control) (p : Bool) (s : State) :
    send c p (marked s)=copies X (if p then 0 else c.gain+1)++send c p (rest s) := by
  cases p <;> rfl

theorem returned (c : Control) (s : State) :
    iterateSource CTS.next (changed c s) (remainder s)=start c (recover c s) := by
  have v := passBy (p:=program c) (slot (low s.x)) (marked s) (copies X (made c s.x))
  have l : (marked s).length=8*(s.y+1) := by
    rw [marked,List.length_append,copies.length]
    change 8+8*s.y=_
    omega
  rw [l,same,←send,extra,onRest,←List.append_assoc,←join] at v
  have u : prefixCount (recover c s)=made c s.x+(if low s.x then 0 else c.gain+1)+
      c.putX s.pc (low s.x) := by
    have g := birth c s
    unfold recover prefixCount at *
    dsimp only
    omega
  have a : copies X (made c s.x+(if low s.x then 0 else c.gain+1))++
      (record c s.pc (low s.x)++copies Y (c.scale (low s.x)*s.y))=word (recover c s) := by
    rw [word,u,join X _ (c.putX s.pc (low s.x)),rest,record]
    simp only [recover,turn,List.append_assoc]
    rw [←join Y,Nat.add_comm (c.putY _ _)]
  rw [a,show 8*(s.y+1)=remainder s by unfold remainder;omega] at v
  exact v

theorem resumes (c : Control) (s : State) (k : Nat) :
    iterateSource CTS.next (changed c s) (remainder s+clock c (recover c s) k)=
      start c (state c (recover c s) k) := by
  rw [Code.plus,returned,reached]

theorem flips (c : Control) (s : State) (h : low s.x=false) (e : c.gain%2=0) :
    low (recover c s).x≠low (turn c s).x ∧
    (recover c s).y=(turn c s).y ∧ (recover c s).pc=(turn c s).pc := by
  simp only [recover,h,ite_false,Bool.false_eq_true]
  simp only [low,ne_eq,decide_eq_decide]
  refine ⟨?_,trivial,trivial⟩
  omega

end Rule30.DoubleRelay.Bobbin.Shift
