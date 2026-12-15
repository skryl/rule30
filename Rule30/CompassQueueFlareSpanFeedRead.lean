import Rule30.CompassQueueFlareSpanFeedResult

/-! The receiver changes none of the high rays through the
critical tap. The full clock still uses the actual merged row,
including its own lower-region calibration for deeper addresses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
open ForwardLoom.Switch (Tape)
open Fast (Clock Top)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open Focus.Path (elapsed)

variable (v : Tape) (b : Bool)

theorem ray : Top (arrange v b) (coord v 35) (fuel b) := by
  intro i
  change run (arrange v b) 0 _=_
  rw [show coord v 35+↑i=coord v (site 2+↑i) by unfold coord site;omega,
    ahead v b (by decide) _ (by unfold site;omega)]
  exact top 2 b i

def reader : Clock where
  x := arrange v b
  d := coord v 35+26
  P := 2
  E := launch 0 (input b)
  H := (ray v b).returns (k:=26) (by cases b <;> decide)
  B j := (coord v 35+26-inspect (start v) (2^(1+j))).toNat
  L j := by
    have h := interior (start v) (2^(1+j))
    have a : start v≤coord v 35 := by unfold start coord;omega
    rw [show 2*2^j=2^(1+j) from (Nat.pow_add 2 1 j).symm,
      show coord v 35+26-↑(coord v 35+26-inspect (start v) (2^(1+j))).toNat=
        inspect (start v) (2^(1+j)) by omega]
    exact (wall v b).changed _

theorem loaded : (reader v b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (fuel b) 1).testBit (27+i.val))=Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(ray v b).run 1 (27+i.val)]
  change frame (arrange v b) 1 (coord v 35+26+1+↑i.val)=_
  exact congrArg (frame (arrange v b) 1)
    (show coord v 35+26+1+↑i.val=coord v 35+↑(27+i.val:Nat) by omega)

theorem taps : (reader v b).tap 1=coord v 56 ∧ (reader v true).tap 7=coord v 45 := by
  constructor
  · rw [(reader v b).locate ((ray v b).higher 21) 1 (by
      rw [show (reader v b).P=2 from rfl];cases b <;> decide)]
    unfold coord;omega
  rw [(reader v true).locate ((ray v true).higher 10) 7 (by
    rw [show (reader v true).P=2 from rfl];decide +kernel)]
  unfold coord;omega

theorem physical : (reader v true).tap 7+↑(786:Nat)=coord v 831 := by
  rw [(taps v true).2]
  unfold coord
  omega

theorem age : (reader v true).E+393=launch 6 [true] := rfl

theorem live : (reader v true).Mark 3 2 ((reader v true).row 393) :=
  ⟨6,[],rfl,((reader v true).parsed (age v) ..).mpr ⟨rfl,rfl⟩⟩

theorem disarmed : ¬(reader v true).Mark 3 2 (fun i => edit v (i+786)) := by
  have u := Late.editedFrame (reader v true) 393 6
  rw [show (reader v true).P*393=786 by rw [show (reader v true).P=2 from rfl],
    show 6+1=7 from rfl,physical] at u
  have e : (fun i => edit v (i+786))=Late.damaged (reader v true) 393 6 := u
  rw [e]
  rintro ⟨j,w,_,p⟩
  exact Late.disarm (age v) j w p

theorem observer : (∃ i,(reader v b).RawReport [1,0,0] 2 i 0) ↔ b=true := by
  rw [←Span.source]
  exact ((reader v b).rawObserver (p:=target) (loaded v b) (w:=input b) rfl).symm

def answer (b : Bool) : Couple.Answer target where
  w := input b
  clock := reader [] b
  loaded := loaded [] b
  launched := rfl
  sound h := by
    apply (observer [] b).mpr
    obtain ⟨t,g⟩ := h
    cases b
    · exact False.elim (silent t g)
    rfl
  answer h := by
    have z := (observer [] b).mp h
    subst b
    refine ⟨2,537893,?_,?_,received⟩
    · exact ((reader [] true).rawMarkedStep (p:=target) (loaded [] true)
        ((reader [] true).start (w:=input true) rfl) 2).mp ⟨rfl,rfl⟩
    change 2*elapsed program (input true) 2<_
    rw [elapsed2];omega

theorem starts : (Couple.Answer.simulation target).Rel
    (CTS.initial program (input b)) (arrange [] b) := (answer b).initRel

theorem returnAndVeto :
    first (arrange [] true) 537893 ∧
    (∀ t,¬Prefix.alarm.fires (run (arrange [] false) t)) ∧
    (∀ t,¬Prefix.alarm.fires (run (edit []) t)) := ⟨received,silent,cancelled⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
