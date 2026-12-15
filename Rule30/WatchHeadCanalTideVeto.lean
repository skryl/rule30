import Rule30.WatchHeadCanalTideTrace

/-! Every crossing on the promised rows is the generated marked
tap. Any continuation of its upper suffix can be discarded, even
repeatedly, without changing the eventual report. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open ForwardLoom.Scale (detector)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem common (i : Int) (e : i<mouth xs n) : sample xs n true i=sample xs n false i :=
  (waiting xs n true i e).trans (waiting xs n false i e).symm

theorem universal {x : Row} (a : ∀i<mouth xs n,x i=sample xs n b i) (u : Nat) :
    detector.fires (run x u) ↔ time xs n+u=report (size xs.length n) ∧ x (mouth xs n)=true :=
  Sluice.after _ _ (Nat.le_of_lt (window xs n).2)
    (fun i l => (a i l).trans (waiting xs n b i l)) u

theorem robust {y : Nat → Row} (h : ∀i<mouth xs n,y 0 i=sample xs n b i)
    (q : Sluice.Front y (mouth xs n) (travel xs n)) :
    (∀u≤travel xs n,¬detector.fires (y u)) ∧
    ∀u,detector.fires (run (y (travel xs n)) u) ↔
      u=Sluice.residual (height (size xs.length n)) ∧ y 0 (mouth xs n)=true :=
  Sluice.exclusive _ _ (Nat.le_of_lt (window xs n).2)
    (fun i l => (h i l).trans (waiting xs n b i l)) q

def flying (t : Nat) := run (physical xs n b) (time xs n+t)
def cell (xs : Bits) (n t : Nat) := mouth xs n-↑t
def interrupt (t : Nat) := flipCell (flying xs n b t) (cell xs n t)

theorem journey (t : Nat) (h : t≤travel xs n) : flying xs n b t (cell xs n t)=b := by
  have g := Sluice.clear _ _ (Nat.le_of_lt (window xs n).2)
  have w : Sluice.Clear (sample xs n b) (mouth xs n) (travel xs n) :=
    fun i a e => (waiting xs n b i e).trans (g i a e)
  have q := (Sluice.ordinary (sample xs n b) (mouth xs n) (travel xs n)).east w t h
  rw [flying,run_add]
  exact q.2.trans (contact xs n b)

theorem flight (t : Nat) (h : t≤travel xs n) {x : Row}
    (e : ∀i<cell xs n t,x i=flying xs n b t i) :
    detector.eventually x ↔ x (cell xs n t)=true := by
  let m := height (size xs.length n)
  have a := (window xs n).2
  have c : Sluice.port m (time xs n+t)=cell xs n t := by
    unfold cell mouth Sluice.port m
    unfold travel at h
    omega
  have l : time xs n+t≤(Sluice.station m).ticks := by unfold m;unfold travel at h;omega
  have d : Sluice.Fresh m x (time xs n+t) := by
    intro i hi
    rw [c] at hi
    rw [e i hi,flying,run_add,run_add]
    exact (Sluice.ordinary (sample xs n b) (mouth xs n) (travel xs n)).west
      (x:=run (Sluice.idle m) (time xs n)) (waiting xs n b) t h i hi
  rw [Sluice.controlled _ _ l d,c]

theorem single (t : Nat) (i : Int) :
    interrupt xs n b t i≠flying xs n b t i ↔ i=cell xs n t := by
  by_cases h : i=cell xs n t <;> simp [interrupt,flipCell,trial,h]

theorem reversal (t : Nat) (h : t≤travel xs n) :
    detector.eventually (interrupt xs n b t) ↔ b=false := by
  have a : ∀i<cell xs n t,interrupt xs n b t i=flying xs n b t i := by
    intro i l
    rw [interrupt,flipCell,trial,if_neg (by omega)]
  rw [flight xs n b t h a,interrupt,flipCell,trial,if_pos rfl,journey xs n b t h,Bool.not_eq_true']

theorem intervention :
    let q := clock xs n b
    detector.eventually (Fork.cut q (address xs.length n+1) (time xs n)) ↔ b=false := by
  dsimp only
  rw [Fork.cut,location]
  have h := reversal xs n b 0 (Nat.zero_le _)
  rw [interrupt,cell,Int.natCast_zero,Int.sub_zero] at h
  exact h

theorem erased :
    let q := clock xs n true
    ¬q.Mark program.size 3 (Fork.viewed q (address xs.length n+1) (time xs n) 0) :=
  Fork.noMark (c:=clock xs n true) (n:=age xs n) (j:=address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank xs n)
    (Fork.contrast (t:=time xs n) (d:=0) (m:=age xs n) rfl) _ _

end Rule30.SparseTag.Tide
