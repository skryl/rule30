import Rule30.TrackStackSignal

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)
open TrackStripe (Trigger Marker locate opened)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

def Ready (a n : Nat) := ∀i,(∃m,0<m ∧ m<a ∧ 8^i∣m) ↔ i<n

def Stop (u : Word) (P : CTS.Program) (T : Nat) :=
  ∃i t a n p d,Marker (TrackStripe.input u) i ∧ Trigger u t ∧ t+(-i).toNat=2*a ∧
    Ready a n ∧ Channel u p ∧ Output (2*a) (fun s => p (a+s)) P n d ∧ T=d+(-i).toNat

variable {u : Word} (h : u≠[]) {P : CTS.Program} {n T : Nat}

theorem ready (u : Word) : Ready (epoch u) n ↔ n=u.length := by
  constructor
  · intro g
    have y (i : Nat) : i<u.length ↔ i<n := (allocated u i).symm.trans (g i)
    have := y n;have := y u.length;omega
  rintro rfl
  exact allocated u

include h in
theorem exact (P : CTS.Program) :
    Stop u P T ↔ ∃d,Output (2*epoch u) (tape u) P u.length d ∧ T=d+body u := by
  have r : (-TrackStripe.edge u).toNat=body u := by unfold TrackStripe.edge;omega
  constructor
  · rintro ⟨i,t,a,m,p,d,f,l,s,z,c,v,w⟩
    rw [(locate ..).mp f,r] at s w
    have y := (opened u a).mp ⟨t,l,s⟩
    subst a
    rw [(ready u).mp z,view h c] at v;exact ⟨_,v,w⟩
  rintro ⟨d,v,w⟩
  obtain ⟨t,f,l⟩ := (opened u (epoch u)).mpr rfl
  obtain ⟨p,c⟩ := existsChannel h
  refine ⟨_,t,_,_,p,d,(locate ..).mpr rfl,f,?_,(ready u).mpr rfl,c,?_,?_⟩
  · rw [r];exact l
  · rw [view h c];exact v
  rw [r];exact w

include h in
theorem detector (P : CTS.Program) :
    (∃T,Stop u P T) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨_,g,_⟩ := (exact h P).mp w
    exact verify h (init ..) g
  intro g
  obtain ⟨d,v⟩ := arrive (start:=2*epoch u) h (init ..) g
  exact ⟨_,(exact h P).mpr ⟨d,v,rfl⟩⟩

include h in
theorem sole {s : Nat} (x : Stop u P T) (y : Stop u P s) : T=s := by
  obtain ⟨_,p,rfl⟩ := (exact h P).mp x
  obtain ⟨_,q,rfl⟩ := (exact h P).mp y
  rw [unique p q]

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    (∃T,Stop (Twin.Fixed.seed p s) Twin.Fixed.program T) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (detector (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ¬Stop (Twin.Fixed.seed p s) Twin.Fixed.program T :=
  fun e => g ((fixed p s).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃T,∀t,Stop (Twin.Fixed.seed p s) Twin.Fixed.program t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => sole (nonempty p s) w v,by rintro rfl;exact v⟩⟩

end Rule30.TrackStack
