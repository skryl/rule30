import Rule30.DoubleRelayMealy

/-! Recover one live register and one output bit at a fixed column.
The observer does not know the sequence of tables, entries or exits. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

structure Instruction where
  emit : State → Bool
  move : State → State

abbrev Program := Nat → Instruction

def data (p : Program) (s : Nat → State) (i : Nat) :=
  if i%3=2 then stamp (p (i/3)).emit (s (i/3)) else s (i/3)

def frameWith {α : Type} (decode : State → State → α)
    (x : State) (b : α) (f : Nat → Bool) (t : Nat) :=
  ∃ y, x≠y ∧ decode x y=b ∧ FiveRead.complete x f (t-13132) ∧
    FiveRead.complete x f (t-6566) ∧ FiveRead.complete y f t

def frame := frameWith output

def report (b : Bool) (f : Nat → Bool) (t : Nat) := ∃ x,frame x b f t

def date (n : Nat) := 19698*n+19201

variable {p : Program} {s : Nat → State} {f : Nat → Bool}

theorem triple (p : Program) (s : Nat → State) (i : Nat) :
    data p s (3*i)=s i ∧ data p s (3*i+1)=s i ∧
    data p s (3*i+2)=stamp (p i).emit (s i) := by
  simp only [data,show 3*i%3=0 by omega,show (3*i+1)%3=1 by omega,show (3*i+2)%3=2 by omega,
    show 3*i/3=i by omega,show (3*i+1)/3=i by omega,show (3*i+2)/3=i by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem framed {α : Type} {d u v : Nat → State} (h : FiveRead.View f d)
    (parts : ∀ i,d (3*i)=u i ∧ d (3*i+1)=u i ∧ d (3*i+2)=v i)
    (sep : ∀ i,u i≠v i) (decode : State → State → α)
    (x : State) (b : α) (t : Nat) :
    frameWith decode x b f t ↔ ∃ i,t=date i ∧ u i=x ∧ decode (u i) (v i)=b := by
  simp only [frameWith,h.events,date]
  constructor
  · rintro ⟨y,w,e,⟨j,U,W⟩,⟨k,l,m⟩,n,r,D⟩
    rw [show k=j+1 by omega] at m
    rw [show n=j+2 by omega] at D
    let i := j/3
    obtain ⟨c,g,z⟩ := parts i
    have q : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by unfold i;omega
    rcases q with q|q|q
    · rw [q,c] at W
      rw [q,z] at D
      refine ⟨i,by omega,W,?_⟩
      rw [←W,←D] at e
      exact e
    · rw [q,g] at W
      rw [q,z] at m
      exact False.elim (sep i (W.trans m.symm))
    rw [show j+1=3*(i+1) by omega,(parts (i+1)).1] at m
    rw [show j+2=3*(i+1)+1 by omega,(parts (i+1)).2.1] at D
    exact False.elim (w (m.symm.trans D))
  rintro ⟨i,l,rfl,rfl⟩
  obtain ⟨c,g,z⟩ := parts i
  exact ⟨_,sep i,rfl,⟨3*i,by omega,c⟩,⟨3*i+1,by omega,g⟩,3*i+2,by omega,z⟩

theorem decoded (h : FiveRead.View f (data p s)) (a : ∀ i,s i≠0)
    (x : State) (b : Bool) (t : Nat) :
    frame x b f t ↔ ∃ i,t=date i ∧ s i=x ∧ (p i).emit (s i)=b := by
  have e (i : Nat) := correct (p i).emit (s i) (a i)
  rw [frame,framed (u:=s) (v:=fun i => stamp (p i).emit (s i)) h
    (triple p s) (fun i => (e i).1)]
  simp only [fun i => (e i).2.2]

theorem events (h : FiveRead.View f (data p s)) (a : ∀ i,s i≠0) (b : Bool) (t : Nat) :
    report b f t ↔ ∃ i,t=date i ∧ (p i).emit (s i)=b := by
  simp only [report,decoded h a]
  exact ⟨fun ⟨_,i,l,_,u⟩ => ⟨i,l,u⟩,fun ⟨i,l,u⟩ => ⟨_,i,l,rfl,u⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
