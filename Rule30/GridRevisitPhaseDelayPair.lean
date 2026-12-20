import Rule30.GridRevisitPhaseDelayPins
import Rule30.HiddenFollowPairBridge

/-!
A truly disjoint trigger mask. The first conjunction of a datum
and a probe sends the standard clock-17 pulse through the clock-34
converter, selecting a literal and its operation on independent
western plates. No conjunction means no marker at any time.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase
open Unary (Program Ahead)
open Bridge (Arrival)
open Ruler (frame)
open Scan (Launched Mark)

def lead := List.replicate 15 false ++ [true,false,false]
def space (f : Pair.Bits) : Pair.Bits := fun i => if i%73=0 then f (i/73) else false
def west (v : Program) := place (Jump.install (fun _ => false) v) 15423 22 lead
def row (f g : Pair.Bits) (v : Program) :=
  Pair.Converter.install 15423 (west v) (space f) (space g)
def address (k : Nat) := 5+10*k

theorem alignment : distance lead=15423 ∧ lead.length=18 ∧ finish .low lead=.low ∧
    744+elapsed .low lead=2482*5 := by decide +kernel

variable {f g : Pair.Bits} {k : Nat}

theorem below (f g : Pair.Bits) (v : Program) (i : Int) (l : i<0) :
    row f g v i=Jump.install (fun _ => false) v i := by
  rw [row,Pair.Converter.west _ _ _ _ _ (by omega),west,
    untouched _ _ _ _ _ (.inl (by rw [alignment.1];omega))]

theorem ahead (f g : Pair.Bits) (v : Program) : Ahead (row f g v) 0 18 v := by
  have e := Jump.ahead (fun _ => false) v
  constructor
  · intro i l
    rw [below _ _ _ _ (by omega)]
    exact e.1 i l
  intro n
  constructor
  · intro i l
    rw [below _ _ _ _ (by omega)]
    exact (e.2 n).1 i l
  intro i l
  rw [below _ _ _ _ (by omega)]
  exact (e.2 n).2 i l

theorem ready (f g : Pair.Bits) (v : Program) :
    Cold (row f g v) 15423 22 lead := by
  have w : Cold (west v) 15423 22 lead := cold _ _ _ _
  exact w.congr (fun i l => (Pair.Converter.west 15423 (west v) (space f) (space g) i l).symm)

theorem spaced (h : Pair.Initial f g k) : Pair.Initial (space f) (space g) (73*k) := by
  constructor
  · simp only [space,show 73*k%73=0 by omega,if_true,show 73*k/73=k by omega]
    exact h.1
  intro i l
  by_cases m : i%73=0
  · rw [space,space,if_pos m,if_pos m]
    exact h.2 _ (by omega)
  rw [space,if_neg m,Bool.false_and]

theorem active (h : Pair.Initial f g k) (v : Program) :
    Launched (row f g v) 0 (address k) v := by
  have e := Pair.Converter.active 15423 (west v) (space f) (space g) (spaced h)
  have w := e.go (ready f g v)
  obtain ⟨d,l,r,z⟩ := alignment
  rw [d,l,r,show (15423:Int)-↑(15423:Nat)=0 by decide,
    show 744+340*(73*k)+elapsed State.low lead=2482*address k by unfold address;omega] at w
  exact ⟨ahead _ _ _,fun i e => (w.1 i e).rephase (by omega),w.2.1,by have := w.2.2;omega⟩

theorem quiet (h : ∀i,(f i && g i)=false) (v : Program) : Dormant (row f g v) 0 v := by
  have g0 : ∀i,(space f i && space g i)=false := by
    intro i
    rw [space,space]
    split
    · exact h _
    rfl
  have p := Pair.Converter.absent 15423 (west v) (space f) (space g) g0
  refine ⟨ahead _ _ _,fun t => ?_⟩
  have e : Cold (row f g v) 15423 22 (lead++[]) := by simpa using ready f g v
  have r := (e.wait (t:=t) (fun i _ => p i)).bottom (p t)
  rw [alignment.1,alignment.2.1,show (15423:Int)-↑(15423:Nat)=0 by decide] at r
  exact r.rephase (by omega)

theorem lookup (h : Pair.Initial f g k) (d : Pair.Bits) (u : Program) :
    let x := row f g (Jump.table d u)
    let j := address k
    let t := time j
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d j) ∧
    (∀n,run x (t+7484*n) (-175-2482*↑n)=d (j+n) ∧
      run x (t+7484*n+3742) (-1416-2482*↑n)=(u (j+n)).apply (d (j+n))) ∧
    ∀c,run (HiddenTile.Relay.put (run x t) (-175) c) 3742 (-1416)=(u j).apply c := by
  have a := active h (Jump.table d u)
  have l : 0<address k := by unfold address;omega
  have w := a.marked
  rw [Jump.entry _ _ _ l] at w
  exact ⟨w.1,w.2,Jump.stream a l,Jump.reuse a⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
