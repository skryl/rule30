import Rule30.CompassBellApertureSevenSoundPortRivetRepriseSender
import Rule30.CompassBellApertureSevenSoundPortRivetReprisePanel

/-! The sender is live at every step on both inputs. This includes
the periods before the reader opens and after it has committed.
A single source symbol controls the first mark and all retries. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)
open Compass.Siren (after)
open Flare.Focus

variable (w : Word)

theorem size : (idle w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [idle,List.length_cons,ih];omega

theorem line (b : Bool) :
    tape w b=Siren.encode (idle w)++b::false::false::false::Siren.encode [true,false] := by
  simp only [tape,input,Siren.encode,Siren.plain,List.map_append,Siren.join]
  rfl

theorem offset : Queue.launch 0 (tape w false)+gap (address w)=Queue.launch 0 (tape w true) := by
  rw [line,line,Queue.added,Queue.added,Queue.body.eq_2 false,Queue.body.eq_2 true,Queue.limit,Siren.size,size,
    show 0+3*(4*(3*w.length))=address w by unfold address delay;omega,
    gap,Nat.pow_succ]
  simp only [show false.toNat=0 from rfl,show true.toNat=1 from rfl,Nat.mul_add,
    Nat.mul_zero,Nat.mul_one,Nat.mul_assoc]
  omega

theorem writing (k : Nat) :
    (after (start w false) (delay w+12*k+5)).tape=
      false::false::false::Siren.encode [false,false,true,false] := by
  rw [Siren.add,ordinary]
  rfl

theorem loud :
    Siren.First source (CTS.initial source.prog (input w true)) (3*w.length) := by
  have f : after (CTS.initial source.prog (input w true)) (3*w.length)=
      CTS.initial source.prog [true,true,false] := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [show 3*(a::w).length=3+3*w.length by simp only [List.length_cons];omega,Siren.add]
      have g : after (CTS.initial source.prog (input (a::w) true)) 3=
          CTS.initial source.prog (input w true) := by
        change after (Seal.state source 0 (false::false::a::input w true)) 3=_
        rw [after,iterateSource,Seal.consume,show Bell.emit source _ false=[] from rfl,List.append_nil,iterateSource,
          Seal.consume,show Bell.emit source _ false=[] from rfl,List.append_nil,iterateSource,Seal.consume,
          show Bell.emit source 2 a=[] by cases a <;> rfl,List.append_nil]
        rfl
      rwa [g]
  refine ⟨by rw [f];exact ⟨rfl,rfl⟩,?_⟩
  intro i h q
  have r : Siren.alarm (after (start w true) (delay w)).tape=true :=
    (Siren.onset ..).mpr ⟨i,by unfold delay;omega,q⟩
  rw [drop] at r
  exact Bool.false_ne_true r

theorem silent :
    ¬Halts CTS.next source.marked (CTS.initial source.prog (input w false)) := by
  rintro ⟨i,q⟩
  have r : Siren.alarm (after (start w false) (delay w+12*(i+1))).tape=true :=
    (Siren.onset ..).mpr ⟨i,by omega,q⟩
  rw [ordinary] at r
  exact Bool.false_ne_true r

theorem noPair (i : Nat) : ¬Siren.Burst (after (start w false) i).tape := by
  intro f
  exact silent w ((Siren.detects ..).mpr ⟨i,(Siren.test _).mpr f⟩)

theorem halts (b : Bool) :
    Halts CTS.next source.marked (CTS.initial source.prog (input w b)) ↔ b=true := by
  cases b
  · exact iff_of_false (silent w) Bool.false_ne_true
  exact iff_of_true ⟨_,(loud w).1⟩ rfl

private theorem frozen {p : CTS.Program} {x : CTS.Config p} (q : CTS.halted x) (i : Nat) :
    after x i=x := by
  have e : CTS.next x=x := by
    cases x with
    | mk j t => change t=[] at q;subst t;rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [Siren.add,ih];exact e

theorem live (b : Bool) (i : Nat) : Path.live prog (tape w b) i := by
  intro u _ q
  have g (v : Nat) (l : u≤v) : (after (start w b) v).tape=[] := by
    rw [show v=u+(v-u) by omega,Siren.add, frozen (x:=after (start w b) u) q]
    exact q
  cases b with
  | false =>
    have h := g (delay w+12*u) (by omega)
    rw [ordinary] at h
    contradiction
  | true =>
    have h := g (copyAt w u) (by unfold copyAt stage;omega)
    rw [retry] at h
    contradiction

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
