import Rule30.WatchRelayFlip

/-!
Change one live register after an arbitrary number of moving
rewrites. All remaining true commands preserve the discrepancy.
The stationary receiver sees opposite answers. The change is
made in a diagnostic copy at that tick.
-/
namespace Rule30.Watched.Control.Fifteen.Relay.Flip

open Store FeedRail
open Twelve.Guard (countFor distance rail returned deadline)

theorem translated (i : Int) (j : Nat) (z : Row) :
    Watched.flip (shift j z) (↑j+i)=shift j (Watched.flip z i) := by
  funext k
  rw [Watched.flip,shift,shift,Watched.flip]
  split <;> rename_i h
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem compare (xs : List Stage) (a b : Bool) (m : a=(!b))
    (h : ∀ s∈xs,s.bit=true) : evaluate xs a=(!evaluate xs b) := by
  induction xs generalizing a b with
  | nil => exact m
  | cons s xs ih =>
    rw [evaluate,evaluate]
    apply ih _ _ _ (fun i hi => h i (by simp [hi]))
    simp [Stage.compute,m,h s (by simp)]

def delay (t u : Nat) := u+(30*countFor t+30)

def Report (z : Row) (t : Nat) (q : Bool) :=
  run z t 2=q ∧ (if q then First z (t+1) else ¬alarm.eventually z)

variable {w v t u : Nat} {q : Bool} {z : Row}

theorem Report.iff (h : Report z t q) : alarm.eventually z ↔ q=true := by
  cases q
  · exact iff_of_false h.2 Bool.false_ne_true
  exact iff_of_true ⟨_,(show First z (t+1) from h.2).1⟩ rfl

theorem report (h : Held w q) (le : u≤t)
    (e : run z u=shift (distance t) (build (rail t probe) (w <<< 1))) :
    Report z (delay t u) q := by
  rw [Twelve.Guard.place] at e
  have a := Twelve.Guard.buffered (t:=u) (d:=countFor t)
    (by unfold countFor;omega) e
  have odd : (Twelve.Guard.payload w).testBit 0=true := by
    simpa using (show Twelve.Guard.payload w%2=1 by unfold Twelve.Guard.payload;omega)
  obtain ⟨b,c⟩ := Twelve.equal (Twelve.Guard.carries h t) odd probe
  have g := a.trans c
  refine ⟨?_,?_⟩
  · rw [delay,g.eq,stored _ b]
  cases q
  · exact mt g.eventual.mp (skip b.value)
  exact g.completes (n:=1) (take b.value)

def remaining (n : Nat) (ys : List Stage) := (stage n).duration+cost ys
def offset (t : Nat) (ys : List Stage) := distance t+length ys

theorem continue_run (n : Nat) (ys : List Stage) (h : Held v q)
    (l : remaining n ys≤t)
    (a : run z (stage n).duration=build (compile ys (rail t probe)) (v <<< 1)) :
    Report (shift (offset t ys) z) (delay t (remaining n ys)) (evaluate ys q) := by
  obtain ⟨b,c⟩ := completes h ys (rail t probe)
  apply report b l
  rw [offset,Nat.add_comm,shifts,remaining,run_add,moved,moved,moved,a]
  rw [←start,c]

def visit (t n w : Nat) (ys : List Stage) :=
  shift (offset t ys) (original n w (compile ys (rail t probe)))
def atCell (t n : Nat) (ys : List Stage) : Int :=
  ↑(offset t ys)+(↑(stage n).width+2)

theorem divergent (h : Held w true) (n : Nat) (ys : List Stage) (l : remaining n ys≤t)
    (cmds : ∀ s∈ys,s.bit=true) :
    let a := visit t n w ys
    let b := Watched.flip a (atCell t n ys)
    let d := delay t (remaining n ys)
    let i : Int := ↑(offset t ys)+2
    a (atCell t n ys)=true ∧
    run a (stage n).duration i=false ∧ run b (stage n).duration i=true ∧
    Report a d (evaluate ys false) ∧ Report b d (!evaluate ys false) ∧
    (alarm.eventually b ↔ ¬alarm.eventually a) := by
  let p := compile ys (rail t probe)
  obtain ⟨f,g⟩ := finish h n p
  obtain ⟨j,k⟩ := (stage n).finish p h
  have c : Report (visit t n w ys) (delay t (remaining n ys)) (evaluate ys false) :=
    continue_run n ys j l k.eq
  have e := continue_run n ys f l g.eq
  rw [compare ys true false rfl cmds] at e
  have m : Watched.flip (visit t n w ys) (atCell t n ys)=shift (offset t ys) (modified n w p) :=
    translated _ _ _
  dsimp only
  rw [m]
  refine ⟨?_,?_,?_,c,e,?_⟩
  · rw [visit,shift,atCell,show ∀ x y : Int,x+y-x=y by intros;omega]
    exact ((stage n).fields p h).2.2.1
  · rw [visit,moved,shift,show ∀ x y : Int,x+y-x=y by intros;omega]
    exact (count h n p).2.2.1
  · rw [moved,shift,show ∀ x y : Int,x+y-x=y by intros;omega]
    exact (count h n p).2.2.2
  rw [c.iff,e.iff]
  simp

theorem sum (xs ys : List Stage) : cost (xs++ys)=cost xs+cost ys := by
  induction xs with
  | nil => simp [cost]
  | cons s xs ih => rw [List.cons_append,cost,ih,cost,Nat.add_assoc]

theorem present (h : Held w q) (xs ys : List Stage) (n t : Nat) :
    run (shift (distance t) (start (xs++stage n::ys) (rail t probe) w)) (cost xs)=
      visit t n (finalWord xs w) ys := by
  rw [moved,(execute h xs (stage n::ys) (rail t probe)).2,start_cons,
    visit,offset,Nat.add_comm,shifts]
  rfl

theorem decisive (h : Held w q) (xs ys : List Stage) (n : Nat)
    (v : evaluate xs q=true) (cmds : ∀ s∈ys,s.bit=true) :
    let ss := xs++stage n::ys
    let z := load ss w probe
    let t := cost ss
    let a := run z (cost xs)
    let b := Watched.flip a (atCell t n ys)
    let d := deadline t-cost xs
    let i : Int := ↑(offset t ys)+2
    a (atCell t n ys)=true ∧
    run a (stage n).duration i=false ∧ run b (stage n).duration i=true ∧
    Report a d (evaluate ys false) ∧ Report b d (!evaluate ys false) ∧
    (alarm.eventually b ↔ ¬alarm.eventually a) := by
  let ss := xs++stage n::ys
  have a := (execute h xs (stage n::ys) (rail (cost ss) probe)).1
  rw [v] at a
  have b : cost ss=cost xs+remaining n ys := sum _ _
  have e : deadline (cost ss)-cost xs=delay (cost ss) (remaining n ys) := by
    unfold deadline delay;omega
  dsimp only
  rw [load,present h,e]
  exact divergent (t:=cost ss) a n ys (by omega) cmds

end Rule30.Watched.Control.Fifteen.Relay.Flip
