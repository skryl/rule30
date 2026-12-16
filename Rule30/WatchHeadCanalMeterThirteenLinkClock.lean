import Rule30.WatchHeadCanalMeterThirteenLinkContact

/-! The repeated three local views return 1,01,1 for every
earlier lap, then 01,1,0 and the empty tape on the terminal lap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Cycle (date pair solo Miss)

def Live (y : Nat → Row) (j : Nat) :=
  read (y (date j))=solo ∧ Cycle.zero (y (date j+5))=pair ∧ Cycle.one (y (date j+12))=solo

def Stop (y : Nat → Row) (j : Nat) :=
  read (y (date j))=pair ∧ Cycle.zero (y (date j+5))=solo ∧
    Cycle.one (y (date j+12))=[false] ∧ read (y (date j+13))=[]

def Report (y : Nat → Row) (j : Nat) :=
  (∀k<j,Live y k) ∧ Stop y j ∧
  FirstAt (fun k => y (date k) 2=true) j ∧
  FirstAt (fun i => hit (y i) 0) (date j+5) ∧ Miss y (date j+13)

def Quiet (y : Nat → Row) :=
  (∀k,Live y k) ∧ (∀k,y (date k) 2=false) ∧ (∀t,¬Cycle.alarm y t)

variable {y : Nat → Row} {j : Nat}

theorem live (h : ∀i≤date j+12,Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0)
    (v : y (date j) 2=false) : Live y j := by
  have s : Lower (y (date j)) 0 6 := (h _ (by omega)).1.phase (by unfold date;omega)
  have e : y (date j) (-3)=false := s 3
  have d := h (date j+5) (by omega)
  have z : Lower (y (date j+5)) 0 11 := d.1.phase (by unfold date;omega)
  have q : y (date j+5) 1=false := Bool.eq_false_iff.mpr fun a => d.2 ⟨z.current,a⟩
  have t : Lower (y (date j+12)) 0 5 := (h _ (by omega)).1.phase (by unfold date;omega)
  have u : y (date j+12) (-2)=true := t 2
  exact ⟨by rw [read,e,v];rfl,by rw [Cycle.zero,q];rfl,by rw [Cycle.one,u];rfl⟩

theorem report (h : ∀i<date j+5,Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0)
    (u : FirstAt (fun k => y (date k) 2=true) j)
    (a : Fire (y (date j+5))) (r : ∀i,y (date j+5+i)=run (y (date j+5)) i) :
    Report y j := by
  have low : y (date j) (-3)=false :=
    ((h (date j) (by omega)).1.phase (u:=6) (by unfold date;omega)) 3
  obtain ⟨c,d,_,m⟩ := Cycle.fromZero (fun _ l => (h _ l).1 3) a r
  refine ⟨fun k l => live (fun i e => h i (by unfold date at *;omega))
    (Bool.eq_false_iff.mpr (u.2 _ l)),⟨?_,c,d,?_⟩,u,⟨a.now,fun i l => (h i l).2⟩,m⟩
  · have s : y (date j) 2=true := u.1
    rw [read,low,s];rfl
  rw [read,m.2.1];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
