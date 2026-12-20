import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestFan

/-!
Install the selectable exit directly behind a generated q2 status.
The west preparation depends only on the geometry and commands.
The first raw accumulator is supplied by the actual timed source.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 5900
set_option maxHeartbeats 2600000

def station (n : Nat) (w : Script) (a : Bool) : Row := fun i =>
  if i≤0 then Commands.program (program w a) n i else false

def pad (j : Int) (n : Nat) (w : Script) (a : Bool) :=
  view (station n w a) (15-(j-193))
def launch (x : Row) (j : Int) (t : Nat) (w : Script) (a : Bool) :=
  view (Port.mount x (pad j (t+144) w a) j t) (offset j (t+144))
def pipe (x : Row) (T m : Nat) (u : ListOf) (w : Script) (a : Bool) :=
  launch (Guard.beam x T m u) (site T m u.length) (epoch T m u.length) w a

variable {x y : Row} {j : Int} {t T L m n : Nat} {a v b : Bool} {u : ListOf} {w : Script}

theorem Piped.tail (h : Piped x n w a b) (i : Int)
    (l : i≤ -(↑(28*(n+endAt n w):Nat):Int)) : x i=Carrier.background i := by
  have p : Commands.Tail (ray x n) (endAt n w) (0+n) := by
    intro j u
    rw [h.left _ (by omega),Nat.zero_add]
    exact Commands.tail (program w a) n j
      (by rw [program,List.length_append,Gates.length,width];unfold endAt at u;omega)
  have q := rewind p (-i).toNat (by omega)
  simp only [Commands.edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,
    show -(↑(-i).toNat:Int)=i by omega] at q
  exact q

theorem intake (left : ∀i,i<j-193 → frame y n i=pad j n w a i)
    (d : frame y n (j-193)=b) :
    Piped (view y (offset j n)) n w a b := by
  have e (i : Int) : ray (view y (offset j n)) n i=frame y n (j-193-15+i) := by
    rw [ray,Guard.probe,offset,show j-193-15+2*↑n+(i-↑n)-↑n=j-193-15+i by omega]
  have f (i : Int) (l : i<15) : ray (view y (offset j n)) n i=station n w a i := by
    rw [e,left _ (by omega),pad,view,show 15-(j-193)+(j-193-15+i)=i by omega]
  refine ⟨fun k l=>(f k (by omega)).trans (if_pos l),?_⟩
  intro i h
  by_cases k : i=14
  · subst i
    rw [show (↑(14:Nat):Int)+1=15 by decide,e,Int.sub_add_cancel,d]
    exact (by decide : ∀v:Bool,v=(Gates.acc v).testBit 14) b
  rw [f _ (by omega),station,if_neg (by omega)]
  exact (by decide +kernel : ∀v:Bool,∀j:Fin 14,false=(Gates.acc v).testBit j.val) b ⟨i,by omega⟩

theorem accept (h : Pending x j (t+wait n v) true) (s : 12∣t) (w : Script) (a : Bool) :
    Piped (launch x j t w a) (t+144) w a (decide (n=0) && !v) := by
  obtain ⟨l,d⟩ := Port.release h s (pad j (t+144) w a)
  exact intake l d

theorem dispatch (h : Bank.Boot x T L b) (d : 0≤count u b) (l : 0<m) (w : Script) (a : Bool) :
    let n := date T m u.length
    4∣n ∧ Piped (pipe x T m u w a) n w a (Guard.test u b) := by
  obtain ⟨s,p⟩ := across h m u d
  have z := accept (Zero.pending p) s w a
  have e : decide (m*(count u b).toNat=0)=decide (count u b=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [e] at z
  exact ⟨by unfold date;omega,z⟩

theorem supply (x : Row) (T m : Nat) (u : ListOf) (w : Script) (a : Bool) :
    Agree (home (pipe x T m u w a) T m u.length) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [home,view,pipe,launch,view,shift,date,Int.add_neg_cancel_left,
    Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
