import Rule30.BobbinLogicPendulumCut

/-! One repeated block, one fixed ending. The actual source has no
supplied timing sequence. The three symbols below specify the trace
against which the initial part of the run is compared. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
open Branch (jump sec)
open Action (rep)
set_option Elab.async false

def block : Tape := [4,0,2,3,4]

def marker (t : Nat) : Tape :=
  if t%3=0 then block else if t%3=1 then [4,0,2,3,0,1] else [4,0,2,3,3,0]

def beat (t : Nat) : Digit := if t%3=2 then 4 else 3

theorem marker.table (t : Nat) : send 2 (marker t)=⟨beat t,marker (t+1)⟩ := by
  have h : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  unfold marker beat
  rcases h with h|h|h
  · rw [h,show (t+1)%3=1 by omega];rfl
  · rw [h,show (t+1)%3=2 by omega];rfl
  rw [h,show (t+1)%3=0 by omega];rfl

theorem marker.exact (t : Nat) : iterate 2 block t=marker t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate,ih,sec,table]

def cut (n : Nat) : Cut := ⟨2,block,rep block n⟩

theorem cut.whole (n : Nat) : (cut n).whole=rep block (n+1) := rfl
theorem cut.clock (n t : Nat) : (cut n).clock t=beat t := by
  rw [Cut.clock.eq]
  change (send 2 (iterate 2 block t)).write=_
  rw [marker.exact,marker.table]

def start (n : Nat) : State := ⟨3,rep block n++[4,0,2,3,0,1]⟩

theorem cut.state (n : Nat) : (cut n).state=start n := by
  change (⟨(send 2 block).write,rep block n++(send 2 block).ones⟩ : State)=_
  rw [show send 2 block=⟨3,[4,0,2,3,0,1]⟩ from marker.table 0]
  rfl

def rear (n t : Nat) := (turns (start n) t).write

def Sync (n t : Nat) := ∀i,i≤t → rear n i=beat i

def Alarm (n t : Nat) (d : Digit) :=
  Sync n t ∧ rear n (t+1)=beat (t+1)+d ∧ d≠0

def Forever (n : Nat) := ∀t,Sync n t

variable {n t : Nat} {d : Digit}

theorem sync (n t : Nat) : Sync n t ↔ Steady 2 (rep block (n+1)) t := by
  have a := Cut.agrees (cut n) t
  simp only [cut.state,cut.clock,cut.whole] at a
  exact a

theorem Sync.next (a : Sync n t) :
    rear n (t+1)=beat (t+1)+delta 2 (rep block (n+1)) t := by
  have b := Cut.next (x:=cut n) ((sync n t).mp a)
  rw [cut.state,cut.clock,cut.whole] at b
  exact b

theorem alarm (n t : Nat) (d : Digit) :
    Alarm n t d ↔ Slip 2 (rep block (n+1)) t d := by
  constructor
  · rintro ⟨h,g,a⟩
    rw [h.next] at g
    exact ⟨(sync _ _).mp h,(show ∀i j k : Digit,i+j=i+k → j=k by decide) _ _ _ g,a⟩
  rintro ⟨h,g,a⟩
  have c := (sync _ _).mpr h
  exact ⟨c,by rw [c.next,g],a⟩

theorem forever (n : Nat) : Forever n ↔ Locked 2 (rep block (n+1)) :=
  ⟨fun h t => (sync _ _).mp (h t),fun h t => (sync _ _).mpr (h t)⟩

theorem suffix (h : Sync n t) :
    ∃r,(turns (start n) t).ones=r++marker (t+1) := by
  have a := Cut.actual (x:=cut n) ((sync _ _).mp h)
  rw [cut.state] at a
  rw [a,Cut.state,Cut.roll.left,Cut.roll.p]
  change ∃r,((cut n).roll t).right++sec (iterate 2 block t) 2=r++marker (t+1)
  rw [marker.exact,sec,marker.table]
  exact ⟨_,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
