import Rule30.TrackPairReadNineLate

/-! Each winning trial determines a label and one of three alignments.
Every sufficiently late slot of that alignment emits a genuine alarm.
The clock tests all three without knowing which alignment works. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Single (span finish Begins tape)
open TrackFlag.Walk (date plan valid wins ticket revisit edge)
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {w z : Word} {i k c e f : Nat}

def alignedTrial (p : CTS.Program) (w : Word) (e : Nat) :=
  valid p e ∧ wins p w e ∧ tape p w e (-8-↑(Single.phase p e))=true

def schedule (p : CTS.Program) (w z : Word) (i : Nat) :=
  i<3 ∧ ∀k,Serial.base (panel p) z≤revisit z i k → alignedTrial p w (revisit z i k)

theorem copyTrial (a : valid p e) (h : wins p w e)
    (u : i<3) (r : tape p w e (-8-↑i)=true)
    (k : ticket (panel p) f=ticket (panel p) e) (l : Single.phase p f=i) :
    alignedTrial p w f := by
  have y : plan p f=plan p e := by rw [plan,plan,k]
  have v : valid p f := by rw [valid,y,k];exact a
  have t : wins p w f := by rw [wins,y];exact h
  refine ⟨v,t,?_⟩
  rw [l,←Single.shared a h v t _ (by omega)]
  exact r

theorem progression (a : Begins p) (g : valid p e) (h : wins p w e) :
    ∃z i,Serial.base (panel p) z≤e ∧ schedule p w z i := by
  obtain ⟨i,u,r⟩ := Single.first a g h
  let z := Serial.label (panel p) (ticket (panel p) e)
  have y : ticket (panel p) e=Serial.base (panel p) z := g.1
  refine ⟨z,i,by rw [←y];exact TrackFlag.Walk.ticketLe ..,u,?_⟩
  intro k l
  exact copyTrial g h u r ((TrackFlag.Walk.returns u l).trans y.symm) (TrackFlag.Walk.aimed u)

def pulse (p : CTS.Program) (z : Word) (i k : Nat) := finish p (revisit z i k)+1

theorem beat (a : Begins p) (s : schedule p w z i)
    (g : Serial.base (panel p) z≤revisit z i k) (l : c+4≤date p (revisit z i k)) :
    Shift.hit table (listenFrom (sample p ((Queue.code p).row w)) c) (pulse p z i k-c)=true := by
  have b := s.2 k g
  exact lateAccepts a b.1 b.2.1 (Single.aligned a b.1 b.2.1 b.2.2) l

theorem timestamp (s : schedule p w z i) (g : Serial.base (panel p) z≤revisit z i k) :
    pulse p z i k+P p*(Queue.body w+1)=
      3*edge p (revisit z i k)+span p (revisit z i k)+1 := by
  have b := s.2 k g
  have v := TrackFlag.Walk.winning b.1 b.2.1
  unfold TrackFlag.Walk.index at v
  have r := congrArg (fun j => P p*j) v
  dsimp only at r
  rw [Nat.mul_add,Nat.mul_left_comm (P p) 3] at r
  unfold pulse finish date edge
  omega

theorem spanStep (p : CTS.Program) (z : Word) (k : Nat) (u : i<3) :
    span p (revisit z i (k+1))=span p (revisit z i k)+6*TrackFlag.Walk.stride z := by
  have h (j : Nat) : Single.phase p (revisit z i j)=i := TrackFlag.Walk.aimed u
  rw [span,span,h,h,TrackFlag.Walk.revisitNext]
  omega

end Rule30.TrackPairRead.Nine
