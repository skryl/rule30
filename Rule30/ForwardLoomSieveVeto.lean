import Rule30.ForwardLoomSieveTrace
import Rule30.WatchHeadCanalForkHead

/-! A one-bit intervention at the generated command removes both
the parse and the stationary response. An unrelated valid-looking
command cannot cause a response, even after a change to that bit. -/
namespace Rule30.ForwardLoom.Sieve
open HiddenTile
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def editedView (d : Nat) (u v : Bits) (b : Bool) : Row :=
  fun i => cut d u v b (time d u v) (i+↑(time d u v))

variable {d : Nat} {u v : Bits} {b : Bool}

private theorem effect (q : Clock) (j t a : Nat) (l : t=q.P*a) :
    Rightmost (fun i => Alder.change q.x t (q.tap j+↑t) t (i+↑t))
      (q.row a) (q.tap j) := by
  rw [Clock.row,←l,Alder.change,if_neg (by omega),Nat.sub_self,run]
  constructor
  · dsimp only
    rw [Ruler.frame,Mast.flip,if_pos rfl]
    simp
  intro i hi
  dsimp only
  rw [Ruler.frame,Mast.flip,if_neg (by omega)]

theorem flip (d : Nat) (u v : Bits) (b : Bool) :
    cut d u v b=Alder.change (physical d u v b) (time d u v) (point d u v) := by
  have f (p : Gate.Layout) : p.edit=Alder.change p.physical p.t p.point := rfl
  exact f (plan d u v b)

theorem changed (d : Nat) (u v : Bits) (b : Bool) :
    let q := clock d u v b
    Rightmost (editedView d u v b) (q.row (age d u v)) (q.tap (address d+1)) := by
  have f := effect (clock d u v b) (address d+1) (time d u v) (age d u v) (timer d u v b)
  rw [location,actual] at f
  unfold editedView
  rw [flip]
  exact f

theorem erased (h : Fits d u v) :
    ¬(clock d u v true).Mark program.size 22 (editedView d u v true) :=
  Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork.noMark
    (v:=List.replicate 21 false++token .U++token .C)
    (rankAt h) (changed d u v true) _ _

theorem cancel (h : Fits d u v) :
    Mirror.Report (cut d u v true) (date d u v) false := by
  have g := edited h true
  have z : value u v (!true)=false := by rw [value,Gate.value];rfl
  rwa [z] at g

theorem reverse (h : Fits d u v) :
    Elm.alarm (cut d u v false) ↔ u.count true=v.count true := by
  rw [(edited h false).1.1,result h,Accept]
  simp

theorem shielded (h : Fits d u v) (z : u.count true≠v.count true) (b : Bool) :
    Mirror.Report (run (physical d u v b)) (date d u v) false ∧
    Mirror.Report (cut d u v b) (date d u v) false := by
  have e (b : Bool) : value u v b=false :=
    Bool.eq_false_iff.mpr fun a => z ((result h).mp a).2
  exact ⟨e b ▸ alarm h b,e (!b) ▸ edited h b⟩

theorem essential (h : Fits d u v) (z : u.count true=v.count true) :
    Elm.First (run (physical d u v true)) (date d u v) ∧
    ¬(clock d u v true).Mark program.size 22 (editedView d u v true) ∧
    ¬Elm.alarm (cut d u v true) ∧
    ¬∃t,Elm.detector.fires (cut d u v true t) := by
  have a := (cancel h).1
  exact ⟨(alarm h true).2 ((result h).mpr ⟨rfl,z⟩),erased h,
    fun e => Bool.false_ne_true (a.1.mp e),fun e => Bool.false_ne_true (a.2.1.mp e)⟩

end Rule30.ForwardLoom.Sieve
