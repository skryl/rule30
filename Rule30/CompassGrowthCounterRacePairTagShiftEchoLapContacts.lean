import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapRenew

/-!
Each successive writer has a raw physical contact on the
same unedited orbit. Its site is fixed during that lap and
advances D between laps. The infinite statement below uses
no moving scanner or controller assumption.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def row (n m c : Nat) (b : Bool) (v : Stream) := Echo.board n (m+1) c b v
def site (n m c k : Nat) := Echo.station n (m+1) c k
def time (c j k : Nat) := 11*group c j k+1

def prepared (n m c : Nat) (b : Bool) (v : Stream) :=
  room n (m+1) c ∧ Payload.repeats (row n m c b v) (Payload.port n (m+1)) (Payload.span m) (delay c)

def contact (r : Nat → Row) (n m c j k : Nat) := r (time c j k) (site n m c k)

variable {n m c i j k : Nat} {b : Bool} {v : Stream}

theorem setup (a : sufficient n (m+1) c) (b : Bool) (v : Stream) : prepared n m c b v := by
  refine ⟨a.1,?_⟩
  have h := Payload.power (Echo.blank a.1 b v) a.2
  intro q l
  apply h
  unfold Payload.span at l ⊢
  omega

theorem time_eq (c j k : Nat) : time c j k=delay c*k+(22*j+1) := by
  rw [time,group,Nat.mul_add,arrival];omega

theorem returned (a : prepared n m c b v) (l : j≤m) (k : Nat) :
    run (row n m c b v) (time c j k) (site n m c k)=
      run (row n m c b v) (22*j+1) (Payload.port n (m+1)) := by
  rw [time_eq]
  exact Payload.arrive (Payload.multiple a.2 k) (by unfold Payload.span;omega)

theorem raw (a : prepared n m c b v) (l : j≤m) (k : Nat) :
    contact (run (row n m c b v)) n m c j k=v j := by
  rw [contact,returned a l,row,Echo.board,Payload.loaded _ _ _ (by unfold Payload.span;omega),
    Payload.strip,decide_eq_true (by unfold Payload.used;omega),if_pos rfl,
    Payload.message,if_neg (by omega),if_pos (by omega),show (22*j+1)/22=j by omega]

theorem physical (a : prepared n m c true v) (l : j≤m) (k : Nat) :
    let w := input c m true v
    let x := contact (run (row n m c true v)) n m c j (k+1)
    let s := source w (writeIndex c j (k+1) x)
    let r := source w (writeIndex c j (k+2) x)
    (source w (6*group c j (k+1)+3)).tape.head?=some x ∧
      writes s (U x) ∧ writes r (U x) ∧
      (CTS.next s).tape[12*c-1]?=some true ∧ r=after (CTS.next s) (12*c-1) := by
  dsimp only
  rw [raw a l]
  exact ⟨payload_head a.1 l v k,lineage a.1 l v k⟩

theorem perpetual (m : Nat) (v : Stream) :
    let n := scaleFor (m+1)
    let c := pairsFor (m+1)
    let z := row n m c true v
    (∀j≤m,∀k,
      let x := contact (run z) n m c j (k+1)
      x=v j ∧ writes (source (input c m true v) (writeIndex c j (k+1) x)) (U x)) ∧
    ¬Halts CTS.next CTS.halted (CTS.initial program (input c m true v)) ∧
    Column.quiet (Column.line z) ∧
    Column.first (Column.line (row n m c false v)) (stopTime (m+1) c+8) := by
  have a := fits (m+1)
  have h := setup a true v
  dsimp only
  refine ⟨fun _ l k => ⟨raw h l _,(physical h l k).2.1⟩,?_,fun t =>
    (silent a.1 v t).2,(alarms a.1 v).2⟩
  rw [halts a.1]
  decide

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
