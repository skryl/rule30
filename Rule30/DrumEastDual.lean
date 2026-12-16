import Rule30.DrumEastDualInstall

/-! Two observations on the same orbit. The first gives a. The
second gives a OR b. A comparison at the first pin changes the
second to NOT a. -/
namespace Rule30.DrumEast.Dual
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
open DrumPitch
open DrumMirror.Rail (shift shifted)

open Rotor.Front.Pulse (eventuallyRepeats half_period)

variable (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row)

theorem firstFeed :
    Packet.Has (Carry.stage (row p n m a b tail) (firstBlock m)) 0 20 (Carry.feed true a) := by
  have e := installed p n m a b tail 0
  rw [route,List.append_assoc] at e
  have u := (waiting e).data.replace (by decide) (first a b)
  have g : 975945+2048*a.toNat=Carry.feed true a := by cases a <;> rfl
  rw [g] at u
  rw [row,coordinates]
  exact u

theorem pins :
    let x := row p n m a b tail
    Penta.Tern.pin x (firstBlock m)=a ∧ Penta.Tern.pin x (secondBlock m)=(a || b) ∧
    Penta.Tern.holds x (firstBlock m) (Penta.Tern.phase true) ∧
    Penta.Tern.holds x (secondBlock m) (Penta.Tern.phase true) := by
  dsimp only
  rw [← Carry.pinAt,← Carry.pinAt,Carry.display,Carry.display]
  have u := firstFeed p n m a b tail
  have v := live p n m a b tail
  exact ⟨(u 11 (by decide)).symm.trans (Carry.feedBit true a),v.arrival,
    Carry.phaseIn (b:=a) u,v.packet⟩

def invert (x : Row) (m : Nat) :=
  toggle (run x (39*firstBlock m)) (-1-18*(firstBlock m:Int))

theorem inverted (x : Row) (m : Nat) : change (Carry.stage x (firstBlock m)) true=
    shift (invert x m) (12+18*(firstBlock m:Int)) := by
  funext i
  rw [change,if_pos rfl,toggle,Carry.stage,shift,invert,toggle]
  rw [show i-12-18*(firstBlock m:Int)=i-(12+18*(firstBlock m:Int)) by omega]
  split <;> split <;> first | rfl | omega

theorem flipPin :
    run (invert (row p n m a b tail) m) 1677 (-1-18*(secondBlock m:Int))=(!a) := by
  have e := (receive p n m a b tail true).arrival
  rw [counterfactual,Carry.stepBy,Recurrent.frame,inverted,shifted] at e
  rw [show (11:Int)-6*(↑(3*43:Nat))-(12+18*(firstBlock m:Int))=
    -1-18*(secondBlock m:Int) by unfold secondBlock;omega] at e
  exact e

theorem westRepeats {x : Row} {k : Nat}
    (h : Carry.Live p n 0 (Carry.stage x k) a b)
    (u d : Nat) (hd : 0<d) (cycle : ∀j, u≤j → p (j+d)=p j) :
    eventuallyRepeats x := by
  have same (j r : Nat) (l : u≤j) : Carry.tape p n (j+d) r=Carry.tape p n j r := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih =>
      rw [Carry.tape,Carry.tape,cycle j l,show j+d+1=j+1+d by omega,ih _ (by omega)]
  have pos : 0<Carry.due n d := Nat.mul_pos (by unfold Carry.span;omega) hd
  have eq : Carry.due n (u+d)=Carry.due n u+Carry.due n d := by
    rw [Carry.due,Nat.mul_add];rfl
  let v := k+Carry.due n (u+d)
  let w := k+Carry.due n u
  have delta : v=w+Carry.due n d := by unfold v w;omega
  apply half_period (39*v) (39*w) (57*Carry.due n d) (-12-57*(v:Int)) (by omega)
  intro i l
  let j := i+12+57*(v:Int)
  have neg : j<0 := by unfold j;omega
  have s := (h.epoch (u+d)).left j neg
  have t := (h.epoch u).left j neg
  rw [← Connect.stage_add,Carry.stage,Carry.west,same u _ (Nat.le_refl _)] at s
  rw [← Connect.stage_add,Carry.stage,Carry.west] at t
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*v:Nat)=j-12-18*(v:Int) by unfold j;omega,
    show i+↑(57*Carry.due n d:Nat)+↑(39*w:Nat)=j-12-18*(w:Int) by unfold j;omega]
  exact s.trans t.symm

theorem periodic (u d : Nat) (hd : 0<d) (cycle : ∀j, u≤j → p (j+d)=p j) :
    eventuallyRepeats (row p n m a b tail) :=
  westRepeats p n true (a || b) (live p n m a b tail) u d hd cycle

theorem copiesForever (j : Nat) :
    Penta.Tern.pin (row Connect.keep n m a b tail)
      (secondBlock m + Carry.due n j)=(a || b) := by
  have e := (live Connect.keep n m a b tail).epoch j
  rw [Connect.fixedPair] at e
  rw [← Carry.pinAt,Connect.stage_add]
  exact e.arrival

end Rule30.DrumEast.Dual
