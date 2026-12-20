import Rule30.GridRevisitPhaseDelayRateSlot
import Rule30.GridRevisitPhaseDelayProbe

/-!
The first jointly high request chooses the length of a prefix of
an independent weight tape. The observed address depends on both
the length and the population count in that prefix. There are no
edits or prefix-counting operations in the encoder.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
open HiddenTile HiddenFollow HiddenFollow.Phase
open Pair (Bits Initial Wave)
open Unary (Program Ahead)
open Dynamic (space lead alignment)
open Bridge (Arrival)
open Ruler (frame)
open Scan (Launched Mark)

def spread (w : Bits) : Bits := fun i => w (i/73)
def row (f g w : Bits) (v : Program) :=
  tape 16187 (Dynamic.row f g v) (space f) (space g) (spread w)
def address (w : Bits) (k : Nat) := 5+31*k+weight w k

theorem expand (w : Bits) (k : Nat) : weight (spread w) (73*k)=73*weight w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have more (i : Nat) (l : i≤73) :
        weight (spread w) (73*k+i)=73*weight w k+i*(w k).toNat := by
      induction i with
      | zero => simpa using ih
      | succ i h =>
        rw [←Nat.add_assoc,weight,h (by omega),spread,show (73*k+i)/73=k by omega,
          Nat.succ_mul i,Nat.add_assoc]
    rw [show 73*(k+1)=73*k+73 by omega,more 73 (by decide),weight,Nat.mul_add]

variable {f g w : Bits} {k : Nat}

theorem stored (f g w : Bits) (v : Program) :
    Holds (row f g w v) 16187 (space f) (space g) (spread w) := held _ _ _ _ _

theorem westward (f g w : Bits) (v : Program) (i : Int) (l : i<16187) :
    row f g w v i=Dynamic.row f g v i := if_pos l

theorem ahead (f g w : Bits) (v : Program) : Ahead (row f g w v) 0 18 v := by
  have h := Dynamic.ahead f g v
  constructor
  · intro i l
    rw [westward _ _ _ _ _ (by omega)]
    exact h.1 _ l
  intro n
  constructor
  · intro i l
    rw [westward _ _ _ _ _ (by omega)]
    exact (h.2 n).1 _ l
  intro i l
  rw [westward _ _ _ _ _ (by omega)]
  exact (h.2 n).2 _ l

theorem ready (f g w : Bits) (v : Program) : Cold (row f g w v) 15423 22 lead :=
  (Dynamic.ready f g v).congr (fun i l => (westward _ _ _ _ _ (by omega)).symm)

theorem body (f g w : Bits) (v : Program) :
    Strip (row f g w v) 15423 764 (Pair.Converter.level 0) := by
  intro i l
  rw [westward _ _ _ _ _ (by omega)]
  exact Pair.Converter.body 15423 (Dynamic.west v) (space f) (space g) i l

theorem receive {y : Row} {j : Int} {m : Nat}
    (s : Strip y j 764 (Pair.Converter.level 0))
    (q : Wave y (j+764) (153+34*m)) : Arrival y j 22 State.low (744+34*m) := by
  have p := Pair.Converter.prepare s q.1
  rw [Pair.Converter.level,show (17+(153+34*m))%34=0 by omega,Pair.layer] at p
  obtain ⟨a,b,_⟩ := Pair.Converter.convert p q.2.1
  rw [←Ruler.add,show 153+34*m+591=744+34*m by omega] at b
  refine ⟨?_,b,by change _=18%34;omega⟩
  intro t l
  by_cases h : t<153+34*m
  · exact Pair.Converter.before s (fun r e => q.1 r (by omega))
  have c := a (t-(153+34*m)) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at c
  exact c.rephase (by omega)

theorem active (h : Initial f g k) (w : Bits) (v : Program) :
    Launched (row f g w v) 0 (address w k) v := by
  have a := (stored f g w v).cross (Dynamic.spaced h)
  rw [duration,expand] at a
  have e := receive (body f g w v) a
  have y := e.go (ready f g w v)
  obtain ⟨d,l,r,z⟩ := alignment
  rw [d,l,r,show (15423:Int)-↑(15423:Nat)=0 by decide,
    show 744+34*(31*(73*k)+73*weight w k)+elapsed State.low lead=
      2482*address w k by unfold address;omega] at y
  exact ⟨ahead _ _ _ _,fun i l => (y.1 i l).rephase (by omega),y.2.1,by have := y.2.2;omega⟩

theorem quiet (h : ∀i,(f i && g i)=false) (w : Bits) (v : Program) :
    Dormant (row f g w v) 0 v := by
  have g0 (i : Nat) : (space f i && space g i)=false := by
    rw [space,space]
    split
    · exact h _
    rfl
  have p (t : Nat) := Pair.Converter.before (body f g w v) ((stored f g w v).silent g0 t)
  refine ⟨ahead _ _ _ _,fun t => ?_⟩
  have e : Cold (row f g w v) 15423 22 (lead++[]) := by simpa using ready f g w v
  have r := (e.wait (t:=t) (fun i _ => p i)).bottom (p t)
  rw [alignment.1,alignment.2.1,show (15423:Int)-↑(15423:Nat)=0 by decide] at r
  exact r.rephase (by omega)

theorem lookup (h : Initial f g k) (w d : Bits) (u : Program) :
    let x := row f g w (Jump.table d u)
    let j := address w k
    let t := time j
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d j) ∧
    (∀n,run x (t+7484*n) (-175-2482*↑n)=d (j+n) ∧
      run x (t+7484*n+3742) (-1416-2482*↑n)=(u (j+n)).apply (d (j+n))) ∧
    ∀c,run (Relay.put (run x t) (-175) c) 3742 (-1416)=(u j).apply c := by
  have a := active h w (Jump.table d u)
  have l : 0<address w k := by unfold address;omega
  have y := a.marked
  rw [Jump.entry _ _ _ l] at y
  exact ⟨y.1,y.2,Jump.stream a l,Jump.reuse a⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
