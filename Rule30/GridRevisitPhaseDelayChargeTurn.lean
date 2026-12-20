import Rule30.GridRevisitPhaseDelayChargeClock

/-!
The changed bit affects the delay only through the remaining source
instructions. The receiver and all table entries remain on their
original clocks through the trial assignment.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
open HiddenFollow.Phase hiding total
open Tally (Job total contact result ending init site ray)
open HiddenTile.Fir (view view_run)
open HiddenTile.Relay (put)
open Unary (Program Ahead Live eval skip)
open Ruler (frame)
open Bridge (Arrival)

def Resume (x : Row) (t k : Nat) (w : Program) :=
  Ahead x 0 (18+t) w ∧ ∃n,Arrival x 0 (18+t) State.low n ∧ t+n=2482*k

variable {x y : Row} {j : Int} {t k p : Nat} {w : Program} {s : State}

theorem reposition (h : Arrival x (j+49113) p s t) :
    Arrival (view x j) 49113 p s t := by
  refine ⟨fun i l => ?_,fun i l => ?_,h.2.2⟩
  · obtain ⟨q,g,e⟩ := h.1 i l
    refine ⟨q,fun b r => ?_,e⟩
    rw [Tap.plane,view,←Int.add_assoc]
    exact g b r
  rw [Tap.plane,view,←Int.add_assoc]
  exact h.2.1 i l

theorem adjusted (a b c d : Bool) (u v : List Job) (w : Program) :
    Arrival (moving a b c u v w d) 49113 (35+90*(85*(u++v).length)+date (init a b c) u)
      State.low (ending d (suffix u v)) := by
  have h := Tally.causal (prep w (u++v).length) a b c d (core u) (suffix u v)
  dsimp only at h
  rw [←split,(counts true _).1,
    show ray (85*(u++v).length)+↑(Tally.time (init a b c) (core u))=
      anchor (u++v).length+↑(date (init a b c) u)+49113 by unfold date anchor;omega] at h
  have g := reposition h
  rw [rebase]
  have q := (Tally.clock (init a b c) (core u)).1
  have m := split_size u v
  unfold date
  exact ⟨fun i l => (g.1 i l).rephase (by omega),g.2.1,by have := g.2.2;omega⟩

theorem ready (a b c d : Bool) (u v : List Job) (w : Program) :
    Cold (moving a b c u v w d) 49113
      (35+90*(85*(u++v).length)+date (init a b c) u) rail := by
  have z := (staged a b c (u++v) w).wait (t:=date (init a b c) u)
    (fun i l => (entry a b c (u++v) w).1 i (Nat.lt_of_lt_of_le l (limit _ _ _)))
  have g := Seek.shift z (-anchor (u++v).length)
  rw [show ray (85*(u++v).length)+ -anchor (u++v).length=49113 by unfold anchor;omega] at g
  refine g.congr (fun i l => ?_)
  rw [unedited a b c u v w d i l,system,Tap.plane,view,show i- -anchor (u++v).length=
    anchor (u++v).length+i by omega]

theorem ahead (a b c d : Bool) (u v : List Job) (w : Program) :
    Ahead (moving a b c u v w d) 0 (18+date (init a b c) u) w := by
  have h := launch a b c (u++v) w
  have p := limit (init a b c) u v
  have q := timing (init a b c) (u++v)
  have g := h.1.wait (t:=date (init a b c) u) (fun i l => h.2.1 i (by omega))
  have m (i : Int) (l : i<0) := unedited a b c u v w d i (by omega)
  constructor
  · intro i l
    rw [m _ (by omega)]
    exact g.1 i l
  intro n
  constructor
  · intro i l
    rw [m _ (by omega)]
    exact (g.2 n).1 i l
  intro i l
  rw [m _ (by omega)]
  exact (g.2 n).2 i l

theorem reroute (a b c d : Bool) (u v : List Job) (w : Program) :
    Resume (moving a b c u v w d) (date (init a b c) u) (target (init a b c) d u v) w := by
  have h := (adjusted a b c d u v w).go (ready a b c d u v w)
  rw [strand.1,strand.2.1,strand.2.2.1,show (49113:Int)-↑(49113:Nat)=0 by decide] at h
  refine ⟨ahead a b c d u v w,_,⟨fun i l => (h.1 i l).rephase (by omega),h.2.1,
    by have := h.2.2;omega⟩,?_⟩
  rw [←Nat.add_assoc,times]

theorem Resume.live (h : Resume x t k w) :
    Live (run x (time k-t)) (-694-↑t) (eval w true (2*k)) (skip w (2*k)) := by
  obtain ⟨r,n,g,l⟩ := h
  have a := ((r.wait g.1).rephase g.2.2).sample g.2.1
  have u := a.travel Unary.certified (2*k)
  rw [←Ruler.add,←Ruler.add,show Tap.value State.low=true by decide,
    show n+(Tap.start State.low+1+3742*(2*k))=time k-t by
      rw [show Tap.start State.low=499 by rfl];unfold time;omega] at u
  have z := u.physical
  rw [show (0:Int)-1194-4983*↑(2*k:Nat)+↑(time k-t:Nat)= -694-↑t by unfold time;omega] at z
  exact z

theorem Resume.raw (h : Resume (view y t) t k w) (n : Nat) :
    run y (time k-t+3742*n) (-175-1241*↑n)=eval w true (2*k+n) := by
  have g := (h.live.travel Unary.certified n).1.raw
  rw [frame,←run_add,view_run,view,Jump.resume,
    show (t:Int)+(-694-↑t-4983*↑n+519+↑(3742*n:Nat))= -175-1241*↑n by omega] at g
  exact g

theorem branch (a b c d : Bool) (u v : List Job) (w : Program) (n : Nat) :
    let e := init a b c
    let k := target e d u v
    run (turn a b c u v w d) (time k-date e u+3742*n) (-175-1241*↑n)=eval w true (2*k+n) :=
  Resume.raw (reroute a b c d u v w) n

theorem changed (a b c r : Bool) (u v : List Job) (d : Seek.Bits) (op : Program) :
    let e := init a b c
    let k := target e r u v
    let x := turn a b c u v (Jump.table d op) r
    let t := time k-date e u
    run x t (-175)=d k ∧ run x (t+3742) (-1416)=(op k).apply (d k) := by
  have g := branch a b c r u v (Jump.table d op) 0
  have h := branch a b c r u v (Jump.table d op) 1
  dsimp only at g h
  have l := (split_key (init a b c) r u v).1
  rw [Nat.add_zero,Nat.add_zero,Jump.entry _ _ _ l] at g
  rw [Jump.applied _ _ _ l] at h
  exact ⟨g,h⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
