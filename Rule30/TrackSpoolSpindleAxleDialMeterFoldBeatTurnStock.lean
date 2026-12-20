import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnLive

/-!
A delayed machine can share the octet. One ordinary neutral command
and at most 1,023 pads align its nominal date with a polling boundary.
No part of the extension depends on the unknown count or payload.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800

def block (k : Nat) : Program := .op 0 :: Dial.pads k
def extend (x : Row) (j : Int) (k : Nat) : Row := fun i=>
  if i<j then Dial.initial j (block k++[.op 0]) i else x i
def edge (j : Int) (k : Nat) := j-↑(326+20*k:Nat)
def leadTime (T : Nat) := (T/12+17+1023)/1024
def align (T : Nat) := 1024*leadTime T-(T/12+17)

variable {x : Row} {j : Int} {t T n k : Nat} {v b : Bool}

theorem align_lt (T : Nat) : align T<1024 := by unfold align leadTime;omega

theorem score (k : Nat) :
    time (block k) 2=216+12*k ∧ cells (block k)=326+20*k ∧ finish (block k) 2=2 := by
  rw [block,time,cells,finish,show Dial.change (.op 0) 2=2 by rfl,
    show ticks (.op 0) 2=216 by rfl,show size (.op 0)=326 by rfl]
  obtain ⟨a,b,c⟩ := Dial.padsScore k 2
  exact ⟨by rw [a],by rw [b],c⟩

theorem installed (x : Row) (j : Int) (k : Nat) :
    Tape (extend x j k) j (block k++[.op 0]) :=
  (Dial.stockReady _ _).copy (fun _ l=>if_pos l)

theorem seam (x : Row) (j : Int) (k : Nat) : Border (extend x j k) j := by
  have p := installed x j k
  rw [block,List.cons_append,Tape] at p
  have z : Has (extend x j k) (j-326) 326 (Weighted.code 0) := p.1
  have f : ∀i : Fin 24,(Weighted.code 0).testBit (302+i.val)=(Weighted.seam 0).testBit i.val :=
    by decide +kernel
  intro i l
  rw [←f ⟨i,l⟩,z (302+i) (by omega),show j-326+↑(302+i:Nat)=j-24+↑i by omega]

theorem held (h : Pending x j t true) (a : 12∣t) (k : Nat) :
    Holds (extend x j k) j t := by
  let y := extend x j k
  have b := seam x j k
  have u : Border x j := by simpa [Ruler.origin] using h.1 0 (by omega)
  have g : Agree y x (j-24) := by
    intro i r
    by_cases d : i<j
    · have q := (b (i-(j-24)).toNat (by omega)).symm.trans (u _ (by omega))
      rw [show j-24+↑(i-(j-24)).toNat=i by omega] at q
      exact q
    exact if_neg d
  refine ⟨a,?_⟩
  intro m l
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _=>rfl
  | succ m ih =>
    have e := ih (by omega)
    have p := ((installed x j k).copy e).stable
    intro i r
    by_cases w : i<j-24
    · rw [Nat.mul_succ,Ruler.add]
      exact (p.1 i w).trans (e i r)
    have q := (h.1 _ l (i-(j-24)).toNat (by omega)).symm.trans (b _ (by omega))
    rw [show j-24+↑(i-(j-24)).toNat=i by omega] at q
    exact (g.front _ _ (by omega)).trans q

theorem output (h : Pending x j t true) (a : 12∣t) (k : Nat) :
    Pending (extend x j k) (edge j k) (t+(216+12*k)) true := by
  have q := held h a k
  have g := installed x j k
  have p : Start (frame (extend x j k) t) j 2 (block k++[.op 0]) := by
    have e := q.keep (t/12) (by omega)
    rw [show 12*(t/12)=t by omega] at e
    refine ⟨g.copy e,?_⟩
    have r : Agree (extend x j k) x j := fun _ z=>if_neg (by omega)
    intro i z
    rw [r.front _ _ (by omega)]
    exact h.2 i z
  have u := whole (block k) p
  have d := Start.skip (block k) p
  have b := Guard.head (n:=0) (cut (block k) g)
  rw [(score k).1,(score k).2.1] at u
  rw [(score k).2.1] at b
  rw [(score k).1,(score k).2.1,(score k).2.2,←Ruler.add] at d
  have w := (q.part (by omega)).then u
  exact Zero.pending (b:=true) ⟨w,b,d.reg⟩

theorem ready (h : Pending x j (T+wait (128*n) v) true) (a : 12∣T) :
    Pending (extend x j (align T)) (edge j (align T)) (charge (leadTime T+n) v) true := by
  rw [show charge (leadTime T+n) v=T+wait (128*n) v+(216+12*align T) by
    unfold charge align leadTime wait;omega]
  exact output h (by unfold wait;omega) _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
