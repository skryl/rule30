import Rule30.LampStopOctaveTimeoutProgram

/-!
A causal test on any nonempty block. A diagnostic experiment changes
one generated decision cell after 1,371 ticks. Every remaining job runs
on the original layout. The resulting count and bit are precisely those
for the forced control value, including the next timeout handoff.
-/
namespace Rule30.LampStop.Octave.Timeout.Stage
open HiddenFollow.Phase hiding elapsed distance
open Grid.Revisit.PhaseCounter
open Fork.Fetch hiding install west
open HiddenTile.Relay (put)
open HiddenTile.Fir (view)
open Ruler (frame)

def edit (x : Row) (j : Int) (d : Bool) := put (run x 1371) (j-498) d

variable {x y : Row} {j : Int} {a : Stage} {c : Count} {e : Job} {v : List Job}

theorem room (f : a.jobs=e::v) : 1371≤a.duration := by
  unfold duration
  rw [f,List.length_cons,records,Job.count]
  omega

private theorem pin (h : ∀i,i<j → x i=a.tape j y i) (u : At x j c) (f : a.jobs=e::v) :
    Ready (frame x 1371) (j-1194-1194) (a.latch c) e v := by
  have w := (header h).1
  rw [f] at w
  exact w.enter (issued h u)

theorem raw (h : ∀i,i<j → x i=a.tape j y i) (u : At x j c) (f : a.jobs=e::v) :
    run x 1371 (j-498)=a.latch c := by
  have g := (pin h u f).1.raw
  rw [frame,show j-1194-1194+519+↑(1371:Nat)=j-498 by omega] at g
  exact g

private theorem shift {i : Int} {p t : Nat} {d : Bool} (w : Signal x i p t d)
    (r : Int) : Signal (view x r) (i-r) p t d :=
  ⟨fun k l => Sentry.viewBorder (w.1 k l) r,Sentry.viewStrip w.2.1 r,w.2.2⟩

theorem sent (h : ∀i,i<j → x i=a.tape j y i) (u : At x j c) (f : a.jobs=e::v) (d : Bool) :
    Signal (edit x j d) (j-a.distance-↑(a.duration-1371:Nat)) (531+13*v.length)
      (a.duration-1371+34*(a.collect d).excess) (a.collect d).bit := by
  have w := (pin h u f).write d
  have z := shift (w.2.2.arrive w.send) (-1371)
  have b : view (put (frame x 1371) (j-1194-1194+519) d) (-1371)=edit x j d := by
    funext i
    rw [view,put,edit,put]
    by_cases k : i=j-498
    · rw [if_pos (by omega),if_pos k]
    rw [if_neg (by omega),if_neg k,frame,show -1371+i+↑(1371:Nat)=i by omega]
  have l := room f
  have m : j-1194-1194-↑e.size-↑(space v)- -1371=j-a.distance-↑(a.duration-1371:Nat) := by
    rw [Stage.distance,f,space_cons]
    omega
  have r : e.cost d-500+elapsed (e.eval d) v=a.duration-1371+34*(a.collect d).excess := by
    have g := a.cost d
    rw [f,elapsed_cons] at g
    have i : 500≤e.cost d := by unfold Job.cost;omega
    omega
  have s : value (e.eval d) v=(a.collect d).bit := by unfold collect;rw [f,Fork.Fetch.value]
  rw [b,m,r,s] at z
  exact z

theorem resume (h : ∀i,i<j → x i=a.tape j y i) (u : At x j c) (f : a.jobs=e::v) (d : Bool) :
    At (run (edit x j d) (a.duration-1371)) (j-a.distance) (a.collect d) ∧
    ∀i,i<j-a.distance → run (edit x j d) (a.duration-1371) i=y i := by
  have z := sent h u f d
  have o := sent h u f (a.latch c)
  have k : edit x j (a.latch c)=run x 1371 := by
    funext i
    rw [edit,put,←raw h u f]
    split
    · rename_i r;rw [r]
    rfl
  rw [k] at o
  have l := room f
  have b : ∀i,i<j-a.distance-↑(a.duration-1371:Nat) → edit x j d i=run x 1371 i := by
    intro i g
    have w : i<j-498 := by rw [Stage.distance,f,space_cons] at g;omega
    rw [edit,put,if_neg (by omega)]
  have a' := align z
  rw [Signal,Nat.add_assoc] at z
  have r := Wheel.move z a'
  rw [Int.sub_add_cancel] at r
  refine ⟨r,?_⟩
  have m := Sentry.stable (p:=531+13*v.length) (t:=a.duration-1371)
    b (fun i l => z.1 i (by omega)) (fun i l => o.1 i (by omega))
  intro i e
  have p := m (i-↑(a.duration-1371:Nat)) (by omega)
  rw [frame,frame,Int.sub_add_cancel,←run_add,show 1371+(a.duration-1371)=a.duration by omega] at p
  exact p.trans ((step h u).2 _ e)

end Rule30.LampStop.Octave.Timeout.Stage
