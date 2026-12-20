import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatArrival

/-!
A repeated neutral command moves q2 to the west. Its regular,
dormant field can cover a stationary detector before the test.
The entire extension depends only on the nominal time.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800

def length (T : Nat) := T/110+2
def nominal (T : Nat) := T+216*length T
def date (T : Nat) := nominal T+144
def west (j : Int) (k : Nat) := j-↑(326*k:Nat)
def ops (k : Nat) : Program := List.replicate k (.op 0)
def line (x : Row) (j : Int) (k : Nat) : Row := fun i=>
  if i<j then Dial.initial j (ops (k+1)) i else x i

variable {x : Row} {j : Int} {t T k n m : Nat} {v : Bool}

theorem split (u : k≤n) : ops (n+1)=ops k++ops (n-k+1) := by
  rw [show n+1=k+(n-k+1) by omega,ops,←List.replicate_append_replicate,ops,ops]

theorem score (k : Nat) : time (ops k) 2=216*k ∧ cells (ops k)=326*k ∧ finish (ops k) 2=2 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [ops,List.replicate_succ,←ops,time,cells,finish,
      show Dial.change (.op 0) 2=2 from rfl,
      show size (.op 0)=326 from rfl, show ticks (.op 0) 2=216 from rfl]
    exact ⟨by omega,by omega,ih.2.2⟩

theorem literal (x : Row) (j : Int) (n : Nat) : Tape (line x j n) j (ops (n+1)) :=
  (Dial.stockReady _ _).copy (fun _ l=>if_pos l)

theorem head (q : Tape x j (ops (n+1))) : Border x j := by
  rw [ops,List.replicate_succ,Tape] at q
  have z : Has x (j-326) 326 (Weighted.code 0) := q.1
  have f : ∀i : Fin 24,(Weighted.code 0).testBit (302+i.val)=(Weighted.seam 0).testBit i.val :=
    by decide +kernel
  intro i l
  rw [←f ⟨i,l⟩,z (302+i) (by omega),show j-326+↑(302+i:Nat)=j-24+↑i by omega]

theorem held (h : Pending x j t true) (a : 12∣t) (n : Nat) :
    Holds (line x j n) j t := by
  let y := line x j n
  have b := head (literal x j n)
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
    have p := ((literal x j n).copy e).stable
    intro i r
    by_cases w : i<j-24
    · rw [Nat.mul_succ,Ruler.add]
      exact (p.1 i w).trans (e i r)
    have q := (h.1 _ l (i-(j-24)).toNat (by omega)).symm.trans (b _ (by omega))
    rw [show j-24+↑(i-(j-24)).toNat=i by omega] at q
    exact (g.front _ _ (by omega)).trans q

theorem through (h : Pending x j t true) (a : 12∣t) (l : k≤n) :
    Holds (line x j n) (west j k) (t+216*k) ∧
    Pending (line x j n) (west j k) (t+216*k) true := by
  have q := held h a n
  have g := literal x j n
  rw [split l] at g
  have p : Start (frame (line x j n) t) j 2 (ops k++ops (n-k+1)) := by
    have e := q.keep (t/12) (by omega)
    rw [show 12*(t/12)=t by omega] at e
    refine ⟨g.copy e,?_⟩
    have r : Agree (line x j n) x j := fun _ z=>if_neg (by omega)
    intro i z
    rw [r.front _ _ (by omega)]
    exact h.2 i z
  have u := whole (ops k) p
  have d := Start.skip (ops k) p
  have b := head (cut (ops k) g)
  rw [(score k).1,(score k).2.1] at u
  rw [(score k).2.1] at b
  rw [(score k).1,(score k).2.1,(score k).2.2,←Ruler.add] at d
  have w := (q.part (by omega)).then u
  exact ⟨w,Zero.pending (b:=true) ⟨w,b,d.reg⟩⟩

theorem continued (h : Pending x j (T+wait n v) true) (a : 12∣T) :
    Pending (line x j (length T)) (west j (length T)) (nominal T+wait n v) true := by
  rw [nominal,show T+216*length T+wait n v=T+wait n v+216*length T by omega]
  exact (through h (by unfold wait;omega) (Nat.le_refl _)).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
