import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoSignal
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnFixed

/-!
The two-record sense program arranges an enabled poll when
the generated letter is first usable. A positive mark makes
the usual signed update. A negative mark adds one more unit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Packet (Has)
open Guard (sense)
open Bank (Mark)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6100

def choose (k : Nat) (x y a : Bool) := init (decide (k%2=0)) x y a
def Decision (z : Row) (k : Nat) (s : Pulse.State) (b : Bool) :=
  z (site k+3)=(!b) ∧
    Pulse.written z (site k)=(s.value+Pulse.amount s+(!b).toNat)%4

structure Impact (z : Row) (k t : Nat) (i : Int) (s : Pulse.State) (b : Bool) : Prop where
  before : t≤time k
  raw : Rule30.run z t i=b
  enabled : (exec s k).en=true
  live : ∀m,m<k → Read z m (exec s m)
  actual : Decision (poll z k) k (exec s k) b
  causes : ∀d,let u := Guard.trial z t i d
    u i=d ∧ (∀r,r≠i → u r=Rule30.run z t r) ∧
    Decision (Rule30.run u (time k-t)) k (exec s k) d

variable {z : Row} {s : Pulse.State} {i e : Int} {k T L t : Nat} {b : Bool}

theorem phase (s : Pulse.State) (k : Nat) :
    (exec s k).en=(s.en == decide (k%2=0)) := by
  induction k with
  | zero => simp [exec]
  | succ k ih =>
    change (!(exec s k).en)=_
    rw [ih]
    by_cases a : k%2=0
    · rw [decide_eq_true a,decide_eq_false (by omega : ¬(k+1)%2=0)]
      cases s.en <;> rfl
    rw [decide_eq_false a,decide_eq_true (by omega : (k+1)%2=0)]
    cases s.en <;> rfl

theorem openGate (k : Nat) (x y a : Bool) : (exec (choose k x y a) k).en=true := by
  rw [phase,choose,init]
  exact beq_self_eq_true _

theorem verdict (l : s.en=true)
    (h : Has z (site k) 5 (bits s (decide (0=(Meter.count sense b).toNat)) (Meter.value sense b))) :
    Decision z k s b := by
  obtain ⟨p,_,r⟩ := logic s (decide (0=(Meter.count sense b).toNat)) (Meter.value sense b)
  have a := Dial.advance (b:=3) h 1 (by decide) 2 (by decide)
  have c := Dial.advance (b:=1) h 2 (by decide) 0 (by decide)
  rw [Ruler.frame,show site k+↑(2:Nat)+↑(1:Nat)=site k+3 by omega] at a
  rw [Ruler.frame,show site k+↑(0:Nat)+↑(2:Nat)=site k+2 by omega] at c
  have f : gap s (decide (0=(Meter.count sense b).toNat)) (Meter.value sense b)=(!b) := by
    rw [gap,l]
    cases b <;> rfl
  refine ⟨(h 3 (by decide)).symm.trans (p.trans f),?_⟩
  rw [Pulse.written,←a,←c,r,f]

theorem impact (h : Mark z T t L i b) (g : Rule30.Pulse.Blank z e) (o : 0≤e)
    (x y a : Bool) :
    let k := Stock.polls T sense.length
    let s := choose k x y a
    Impact (coupled z T sense s) k t (probe T sense.length t i) s b := by
  let k := Stock.polls T sense.length
  let s := choose k x y a
  have l : 0<sense.length := by decide
  have r := Stock.space T l
  have q := h.early
  have p := (linked g o h.boot (Guard.logic.1 b) s).loaded
  refine ⟨by unfold time;unfold age at r;omega,rawMark h g o Guard.logic.1 s,openGate _ _ _ _,
    fun _ e=>p.before (by omega),?_,?_⟩
  · have w := p.atVisit (k:=k) (by unfold k;omega)
    rw [show decide (k=Stock.polls T sense.length+(Meter.count sense b).toNat)=
      decide (0=(Meter.count sense b).toNat) by
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];unfold k;omega] at w
    exact verdict (openGate _ _ _ _) w
  intro d
  refine ⟨if_pos rfl,fun _ e=>if_neg e,?_⟩
  have w := response h Guard.logic.1 l s d (Nat.zero_le _)
  dsimp only at w
  rw [Nat.add_zero] at w
  exact verdict (openGate _ _ _ _) w

theorem Impact.separates (h : Impact z k t i s b) :
    let result := fun d=>Pulse.written (Rule30.run (Guard.trial z t i d) (time k-t)) (site k)
    result false≠result true := by
  have a := (h.causes false).2.2.2
  have c := (h.causes true).2.2.2
  dsimp only
  rw [a,c]
  simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false]
  omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
