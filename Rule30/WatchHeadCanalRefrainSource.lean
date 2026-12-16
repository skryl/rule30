import Rule30.WatchHeadCanalRefrain

/-! Compact Siren for a singleton at a marked one-rule source. The
positive command writes the flag, skipping the three vacuous padding
pops. Every subsequent queue agrees with the original compilation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Compass.Pulse (Word)
open Compass.Siren (flag render train)
open Flare.Focus.Path (state live plus)

def source : Plan.Target :=
  ⟨⟨1,by decide,fun _ => []⟩,⟨0,by decide⟩,4,by decide,by decide⟩

def marked (a : Bool) :=
  Halts CTS.next source.marked (CTS.initial source.prog [a])

theorem mark (a : Bool) : marked a ↔ a=true := by
  cases a
  · refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    cases i
    · exact Bool.false_ne_true (Option.some.inj h.2)
    exact Queue.silent (p:=source) (c:=CTS.next (CTS.initial source.prog [false])) rfl _ h
  exact iff_of_true ⟨0,⟨rfl,rfl⟩⟩ rfl

def program : CTS.Program := ⟨1,by decide,fun _ => Siren.flag⟩
def current (a : Bool) (k : Nat) := state program [a] k
def original (a : Bool) (k : Nat) := Siren.after (Siren.start source [a]) k
def ready (m : Nat) : CTS.Config program :=
  ⟨⟨0,by decide⟩,render (train (m+1))⟩

theorem opening (a : Bool) :
    (current a 1).tape=(original a 4).tape ∧
    (original a 1).tape=[false,false,false]++(current a 1).tape := by
  cases a <;> exact ⟨rfl,rfl⟩

private theorem longer (k : Nat) :
    render (train k)++Siren.flag=render (train (k+1)) := by
  rw [Siren.rear,Siren.join]
  rfl

private theorem grow (m : Nat) :
    iterateSource CTS.next (ready m) 4=ready (m+1) := by
  let v := render (train m)
  have g : iterateSource CTS.next (ready m) 4=
      (⟨⟨0,by decide⟩,v++Siren.flag++Siren.flag⟩ : CTS.Config program) := by
    have e : ready m=⟨⟨0,by decide⟩,Siren.flag++v⟩ := by
      rw [ready,Siren.more];rfl
    rw [e]
    simp [iterateSource,CTS.next,Siren.flag,program]
  rw [g,show v=render (train m) from rfl,longer,longer]
  rfl

theorem aligned (m : Nat) :
    current true (1+4*m)=ready m ∧
    original true (4+4*m)=Siren.packet source (m+1) (train (m+1)) := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show 1+4*(m+1)=1+4*m+4 by omega,show 4+4*(m+1)=4+4*m+4 by omega]
    constructor
    · rw [current,state,plus]
      change iterateSource CTS.next (current true (1+4*m)) 4=_
      rw [ih.1,grow]
    rw [original,Siren.add]
    change Siren.after (original true (4+4*m)) 4=_
    rw [ih.2,Siren.more m,Siren.cycle,Siren.write,
      Siren.rear (m+1),Siren.rear m,List.append_assoc]
    rfl

theorem agrees (k : Nat) :
    (current true (1+k)).tape=(original true (4+k)).tape ∧
    (current true (1+k)).tape≠[] := by
  obtain ⟨m,d,l,rfl⟩ : ∃m d,d<4 ∧ k=4*m+d := ⟨k/4,k%4,by omega,by omega⟩
  rw [←Nat.add_assoc,←Nat.add_assoc,current,state,plus _ (1+4*m) d,
    original,Siren.add _ (4+4*m) d]
  change (iterateSource CTS.next (current true (1+4*m)) d).tape=
    (Siren.after (original true (4+4*m)) d).tape ∧
    (iterateSource CTS.next (current true (1+4*m)) d).tape≠[]
  rw [(aligned m).1,(aligned m).2,ready,Siren.more m]
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨rfl,List.cons_ne_nil _ _⟩
  · rw [Siren.pulse];exact ⟨rfl,List.cons_ne_nil _ _⟩
  · rw [Siren.duplicate];exact ⟨rfl,List.cons_ne_nil _ _⟩
  rw [Siren.twice,Siren.join]
  simp [iterateSource,CTS.next,Siren.render,Siren.letter,Siren.flag,program,List.append_assoc,Seal.state]

theorem active (k : Nat) : Flare.Focus.Path.live program [true] k := by
  rintro (_|i) _
  · exact List.cons_ne_nil _ _
  rw [Nat.add_comm]
  exact (agrees i).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
