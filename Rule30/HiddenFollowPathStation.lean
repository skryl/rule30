import Rule30.HiddenFollowPathDark
import Rule30.HiddenFollowPhaseSlots

/-!
First reporting time at a fixed physical site amid arbitrary ordinary
commands. The path preceding the chosen sample is an arbitrary list
of true and false plates. All suffix cells after that sample are free.
-/
namespace Rule30.HiddenFollow.Phase.Path
open HiddenTile
open HiddenTile.Fir (view)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Ruler (frame)
open Bridge (Arrival)
open Tally (mark)

variable {x y : Row} {j i : Int} {p t u r : Nat} {s : State} {v w : List Bool}

def Report (x : Row) (i : Int) (t : Nat) (d : Bool) :=
  (∀r,r<t → ∀e,¬Mark (run x r) i e) ∧ (∀e,Mark (run x t) i e ↔ e=d) ∧
  run x t i=d

theorem take (c : Cold x j p (v++w)) : Cold x j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [List.cons_append,Cold] at c
    exact ⟨c.1,ih c.2⟩

theorem subluminal (s : State) (v : List Bool) : elapsed s v≤distance v := by
  induction v generalizing s with
  | nil => exact Nat.le_refl _
  | cons b v ih =>
    rw [elapsed,distance]
    exact Nat.add_le_add (by cases b <;> cases s <;> decide) (ih _)

theorem protected_run (a : Arrival x j p s t) (c : Cold x j p (v++[true]))
    (g : Cold y j (p+u) (v++[true]))
    (l : j-↑(distance v)-1194≤i) (h : i<j) (early : u≤t+elapsed s v)
    (clear : i+↑u+144<j-↑(distance v)+↑t+↑(elapsed s v)) :
    frame x u i=y i := by
  induction v generalizing j s p t with
  | nil =>
    rw [distance] at l
    rw [elapsed] at early
    have z := c.wait (t:=u) (fun k w => a.1 k (by omega))
    let q := (i-(j-1194)).toNat
    have r : q<span true := by change q<1194;unfold q;omega
    rw [show i=j-↑(span true)+↑q by rw [show span true=1194 by rfl];unfold q;omega,
      z.1 q r,g.1 q r]
  | cons b v ih =>
    rw [List.cons_append,Cold] at c g
    rw [distance] at l clear
    rw [elapsed] at early clear
    by_cases f : i<j-↑(span b)
    · have z : Cold x j p [b] := ⟨c.1,trivial⟩
      have e := a.go z
      rw [distance,elapsed,finish,distance,elapsed,finish,Nat.add_zero,Nat.add_zero] at e
      rw [List.length_singleton,Nat.mul_one] at e
      rw [show p+u+13=p+13+u by omega] at g
      exact ih e c.2 g.2 (by omega) f (by omega) (by omega)
    let q := (i-(j-↑(span b))).toNat
    have m : q<span b := by unfold q;omega
    have k : q+u+144<t+s.cost b := by
      have := subluminal (s.next b) v
      unfold q
      omega
    rw [show i=j-↑(span b)+↑q by unfold q;omega,protected_plate a c.1 m k,g.1 q m]

theorem station (a : Arrival x j p s t) (c : Cold x j p (v++[true]))
    (date : t+elapsed s v+mark (finish s v)=r)
    (site : j-↑(distance v)-675+↑r=i) (inside : i+16<j) :
    Report x i r (Tap.value (finish s v)) := by
  have e := a.go (take c)
  have z := (c.skip.wait e.1).rephase e.2.2
  have m : mark (finish s v)≤514 := by cases finish s v <;> decide
  have now : Mark (run x r) i (Tap.value (finish s v)) := by
    have g := Grid.Revisit.PhaseCounter.Delay.Scan.written e.2.1 z.1
    rw [←Ruler.add,date] at g
    intro k l
    rw [←g k l,frame,show j-↑(distance v)-675+↑k+↑r=i+↑k by omega]
  have raw : run x r i=Tap.value (finish s v) := by
    have b := now 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at b
    exact b.trans (by cases Tap.value (finish s v) <;> decide)
  refine ⟨?_,?_,raw⟩
  · intro u l d w
    by_cases f : u≤t+elapsed s v
    · have g := cold (fun _ => false) j (p+u) (v++[true])
      apply dark (i:=i-↑u) g (by omega) (by
        rw [distance_append,show distance [true]=1194 by rfl];omega) d
      intro k b
      have q := protected_run (i:=i-↑u+↑k) a c g (by omega) (by omega) f (by omega)
      rw [←q,frame,show i-↑u+↑k+↑u=i+↑k by omega]
      exact w k b
    apply Grid.Revisit.PhaseCounter.Delay.Scan.before e.2.1 z.1
      (t:=u-(t+elapsed s v)) (by omega) d
    intro k b
    rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega),view,frame]
    unfold Grid.Revisit.PhaseCounter.Delay.Scan.point
    rw [show j-↑(distance v)-1194+(↑(519+(mark (finish s v)-(u-(t+elapsed s v))):Nat)+↑k)+↑u=
      i+↑k by omega]
    exact w k b
  intro d
  constructor
  · intro y
    have b := y 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,raw] at b
    exact (b.trans (by cases d <;> decide)).symm
  intro y
  rwa [y]

end Rule30.HiddenFollow.Phase.Path
