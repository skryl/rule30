import Rule30.WatchHeadCanalEncore

/-! An unmarked command generates the marked one. At that command
boundary the compact one-rule routine takes over. The raw queue agrees
with every full Siren queue after the two sets of three padding pops. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Compass.Siren (render train)

def program : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then [true] else Siren.flag⟩
def goal : Plan.Target := ⟨program,⟨1,by decide⟩,4,by decide,by decide⟩
def marked (a : Bool) := Halts CTS.next goal.marked (CTS.initial program [a])
def original (a : Bool) (k : Nat) := Siren.after (Siren.start goal [a]) k

theorem unmarked (a : Bool) : ¬goal.marked (CTS.initial program [a]) := by
  intro h
  exact (by decide : (0:Nat)≠1) (congrArg Fin.val h.1)

theorem mark (a : Bool) : marked a ↔ a=true := by
  cases a
  · refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    cases i
    · exact unmarked false h
    exact Queue.silent (p:=goal) (c:=CTS.next (CTS.initial program [false])) rfl _ h
  exact iff_of_true ⟨1,⟨rfl,rfl⟩⟩ rfl

theorem opening :
    goal.marked (CTS.next (CTS.initial program [true])) ∧
    (original true 4).tape=Siren.encode [true] ∧
    (original true 5).tape=[false,false,false]++Siren.flag ∧
    (original true 8).tape=Siren.flag ∧ (original false 4).tape=[] :=
  ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem aligned (m : Nat) :
    original true (8+4*m)=Siren.packet goal (m+2) (train (m+1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 8+4*(m+1)=8+4*m+4 by omega,original,Siren.add]
    change Siren.after (original true (8+4*m)) 4=_
    rw [ih,Siren.more m,Siren.cycle,Siren.write,
      Siren.rear (m+1),Siren.rear m,List.append_assoc]
    rfl

theorem agrees (k : Nat) :
    (Refrain.current true (1+k)).tape=(original true (8+k)).tape := by
  obtain ⟨m,d,l,rfl⟩ : ∃m d,d<4 ∧ k=4*m+d := ⟨k/4,k%4,by omega,by omega⟩
  rw [←Nat.add_assoc,←Nat.add_assoc,Refrain.current,Flare.Focus.Path.state,
    Flare.Focus.Path.plus _ (1+4*m) d,original,Siren.add _ (8+4*m) d]
  change (iterateSource CTS.next (Refrain.current true (1+4*m)) d).tape=
    (Siren.after (original true (8+4*m)) d).tape
  rw [(Refrain.aligned m).1,aligned m,Refrain.ready,Siren.more m]
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · rfl
  · rw [Siren.pulse];rfl
  · rw [Siren.duplicate];rfl
  rw [Siren.twice,Siren.join]
  simp [iterateSource,CTS.next,Siren.render,Siren.letter,Siren.flag,
    Refrain.program,List.append_assoc,Seal.state]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
