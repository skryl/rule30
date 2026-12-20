import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetRun

/-!
Reading the seven raw cells is enough to identify all operands.
The signed write in the enabled branch uses the newly generated
bit at the preceding return.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
open Ruler (frame)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def acc (z : Row) : Fin 4 := ⟨((z 3).toNat+2*(z 2).toNat)%4,by omega⟩
def read (z : Row) : Data := ⟨z 6,z 7,z 8,z 5,z 4,acc z⟩
def pulse (z : Row) := z 6 ^^ (z 7 && z 8)
def enabled (z : Row) := z 5 ^^ (z 7 && !z 8)
def signed (b : Bool) (r : Fin 4) : Fin 4 := ⟨(r.val+if b then 3 else 1)%4,by omega⟩
def atTime (z : Row) (k : Nat) := frame z (duration k)

variable {z w : Row} {x : Data}

theorem record (x : Data) :
    let v := x.box.seed
    v.testBit 0=x.acc.val.testBit 1 ∧ v.testBit 1=x.acc.val.testBit 0 ∧
    v.testBit 2=x.bit ∧ v.testBit 3=x.gate ∧ v.testBit 4=x.hi ∧
    v.testBit 5=x.dir ∧ v.testBit 6=x.lo ∧
    (v >>> 7)=panel 5 >>> 3 := by
  rcases x with ⟨h,d,l,g,b,r⟩
  revert h d l g b r
  decide +kernel

theorem Fits.pins (h : Fits z x) :
    z 2=x.acc.val.testBit 1 ∧ z 3=x.acc.val.testBit 0 ∧ z 4=x.bit ∧
    z 5=x.gate ∧ z 6=x.hi ∧ z 7=x.dir ∧ z 8=x.lo := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := record x
  have q := h.state.2
  exact ⟨(q 0 (by decide)).symm.trans a,(q 1 (by decide)).symm.trans b,
    (q 2 (by decide)).symm.trans c,(q 3 (by decide)).symm.trans d,
    (q 4 (by decide)).symm.trans e,(q 5 (by decide)).symm.trans f,
    (q 6 (by decide)).symm.trans g⟩

theorem Fits.literal (h : Fits z x) :
    read z=x ∧ acc z=x.acc ∧ pulse z=x.carry ∧ enabled z=x.enabled := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h.pins
  have u : acc z=x.acc := by
    apply Fin.ext
    simp only [acc,a,b]
    exact (by decide +kernel : ∀r : Fin 4,
      ((r.val.testBit 0).toNat+2*(r.val.testBit 1).toNat)%4=r.val) _
  rw [read,u,c,d,e,f,g,pulse,enabled,e,f,g,d]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem free (w : Row) (x y : Data) (i : Int) (l : i<2 ∨ 8<i) :
    board w x i=board w y i := by
  rcases l with h|h
  · rw [(tails w x).1 _ h,(tails w y).1 _ h]
  by_cases u : i<57
  · have a := (record x).2.2.2.2.2.2.2.trans (record y).2.2.2.2.2.2.2.symm
    have q := congrArg (fun v : Nat=>v.testBit ((i-2).toNat-7)) a
    dsimp only at q
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 7+((i-2).toNat-7)=(i-2).toNat by omega,
      (installed w x).state.2 _ (by omega),(installed w y).state.2 _ (by omega),
      show (2:Int)+↑(i-2).toNat=i by omega] at q
    exact q
  simp only [board,Quart.board,if_neg (show ¬i<2 by omega),
    if_neg (show ¬i<6 by omega),if_neg u]
  rfl

theorem physical (h : Fits z x) (k : Nat) :
    let y := atTime z k
    let u := atTime z (k+1)
    read u=(read y).next ∧ u 4=(y 4 ^^ pulse y) ∧
    (pulse y=true → enabled y=true → acc u=signed (y 4) (acc y)) := by
  have a := (h.after k).literal
  have b := (h.after (k+1)).literal
  have e := (h.after k).pins.2.2.1
  have f := (h.after (k+1)).pins.2.2.1
  dsimp only [atTime]
  rw [b.1,a.1,f,e,a.2.2.1,a.2.2.2,a.2.1,b.2.1,exec]
  refine ⟨rfl,rfl,?_⟩
  intro c d
  simp only [Data.next,Data.written,c,d,Bool.not_true,Bool.and_false,if_false,
    Data.negative,if_true,signed]
  rfl

theorem consumes (h : Fits z x) (c : x.carry=true) (d : x.enabled=true) (k : Nat) :
    let y := atTime z k
    let v := atTime z (k+1)
    let w := atTime z (k+2)
    v 4=(!y 4) ∧ acc w=signed (v 4) (acc v) ∧ acc w≠signed (y 4) (acc v) := by
  have const (j : Nat) : pulse (atTime z j)=true ∧ enabled (atTime z j)=true := by
    have a := (h.after j).literal
    rw [atTime,a.2.2.1,a.2.2.2]
    clear a
    induction j with
    | zero => exact ⟨c,d⟩
    | succ j ih => exact ih
  have a := (physical h k).2.1
  rw [(const k).1,Bool.xor_true] at a
  have b := (physical h (k+1)).2.2 (const _).1 (const _).2
  refine ⟨a,b,?_⟩
  rw [b,a]
  exact (by decide +kernel : ∀g : Bool,∀r : Fin 4,signed (!g) r≠signed g r) _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
