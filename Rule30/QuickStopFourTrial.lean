import Rule30.QuickStopFourSimulation
import Rule30.CompassQueueFourEdge

/-! The marked command is tried twice. On 01 it first sees
an original zero. The unmarked writer consumes the remaining
original one and creates 10, giving the decisive generated one.
On 001 the second opportunity reads another original symbol. -/
namespace Rule30.Quick.Stop.Free.Port.Loop
open Rotor.Front.Pair.Compass.Queue
open Port.Queue (Denied denied Stable local_eq)
open Flare.Retry.Anchor.Duet (edit)
open Fast (Clock)
open Rotor.Front.Pair.Compass.Pulse (Word)

def child := Tape.pair false true
def direct := Tape.triple false false true
def late := Tape.triple false true true

def Trial (s : Tape) (k t : Nat) (i : Int) (w : Word) :=
  let c := clock s
  stamp s k=t ∧ (current s k).tape=w ∧
    i=c.tap (2*k)+↑t ∧
    ∀ j v,Four.parse c (Ruler.frame (start s) t) j v=true ↔ k=j ∧ v=w

private theorem trial {s : Tape} {k t : Nat} {i : Int} {w : Word}
    (h : stamp s k=t) (a : (current s k).tape=w)
    (e : (clock s).tap (2*k)+↑t=i) (g : Can s k) : Trial s k t i w := by
  refine ⟨h,a,e.symm,?_⟩
  have b := (Four.reaches (liveTo s g)).2
  change (clock s).E+Four.elapsed program (tape s) k=Four.age k (current s k).tape at b
  rw [a] at b
  rw [←h]
  exact Four.parsed (clock s) b

theorem generated :
    Trial child 0 0 82 [false,true] ∧
    Trial child 1 4 83 [true] ∧
    Trial child 2 204 280 [true,false] ∧
    ¬Four.Report (clock child) [0,2] 0 0 0 ∧
    ¬Four.Report (clock child) [0,2] 0 1 0 ∧
    Four.Report (clock child) [0,2] 0 2 0 ∧
    First (issued (start child)) 144 ∧
    (∀ t, reports (start child) t ↔ t=1616) := by
  have h : (clock child).tap 4=76 :=
    (clock child).locate ((upper _).higher 27) 4
      (by rw [show (clock child).P=2 from rfl];decide +kernel)
  have u := firstReport child
  refine ⟨trial rfl rfl ?_ (.inr (by decide)),trial rfl rfl ?_ (.inr (by decide)),
    trial rfl rfl ?_ (.inr (by decide)),u.2.1 0 (by decide),u.2.1 1 (by decide),
    u.1.mp rfl,(positive child rfl).1,(loss child rfl).2.1⟩
  · rw [show 2*0=0 by decide,first];rfl
  · rw [show 2*1=2 by decide,second];rfl
  rw [show 2*2=4 by decide,h];rfl

theorem originals : Trial direct 2 20 96 [true] ∧
    Trial late 2 780 856 [true,true,false] := by
  constructor
  · apply trial rfl rfl _ (.inr (by decide))
    rw [direct,show 2*2=4 by decide,last];rfl
  apply trial rfl rfl _ (.inr (by decide))
  rw [late,show 2*2=4 by decide,last];rfl

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem writer_denied : Denied (start child) 4 82 := by
  refine denied (k:=1) (n:=20) (r:=26) (ready _) (east _ _)
    (fun j h => (positive child rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

theorem child_denied : Denied (start child) 204 279 := by
  refine denied (k:=19) (n:=123) (r:=22) (ready _) (east _ _)
    (fun j h => (positive child rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

theorem direct_denied : Denied (start direct) 20 95 := by
  refine denied (k:=2) (n:=46) (r:=15) (ready _) (east _ _)
    (fun j h => (positive direct rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

private theorem toggle (s r : Tape) (i : Nat)
    (e : load r=load s ^^^ 2^i) :
    Flare.Copy.flip (start s) (1+↑i)=start r := by
  funext j
  by_cases w : j≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,j= -↑u := ⟨(-j).toNat,by omega⟩
    rw [Flare.Copy.flip,if_neg (by omega),(ready _).1,(ready _).1]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,j=1+↑u := ⟨(j-1).toNat,by omega⟩
  rw [Flare.Copy.flip,start,start,seedRow,seedRow,Decade.east,Decade.east,e,
    Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=u
  · subst i
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false h,Bool.xor_false]

theorem initial_edits :
    Flare.Copy.flip (start (.pair true true)) 82=start child ∧
    Flare.Copy.flip (start child) 79=start (.pair false false) ∧
    Flare.Copy.flip (start late) 76=start branch ∧
    Stable (Flare.Copy.flip (start late) 76) := by
  have h : Flare.Copy.flip (start late) 76=start branch := toggle _ _ 75 (by decide)
  exact ⟨toggle _ _ 81 (by decide),toggle _ _ 78 (by decide),h,by rw [h];exact negative _ rfl⟩

theorem late_unchanged (t : Nat) (l : t≤912) (i : Int) (e : i≤4) :
    Flare.Retry.Anchor.Duet.edit (start late) 780 856 t i=run (start late) t i := by
  rw [Flare.Retry.Anchor.Duet.edit]
  split
  · rfl
  exact local_eq (i:=855) (start late) (d:=780) (by omega) (by omega)

theorem late_survives : alarm.fires (Flare.Retry.Anchor.Duet.edit (start late) 780 856 912) := by
  have h := (exact late 912).mpr ⟨rfl,rfl⟩
  intro j
  have l : alarm.start+↑j.val≤4 := by
    have b := j.isLt
    change j.val<5 at b
    change (0:Int)+↑j.val≤4
    omega
  rw [late_unchanged _ (by decide) _ l]
  exact h j

end Rule30.Quick.Stop.Free.Port.Loop
