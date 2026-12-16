import Rule30.WatchHeadCanalTwinNorFIFOEdit

/-! Every drain block carries both data bits to its successor.
The source and alarms visibly distinguish all four independent
edits even after this arbitrarily long delay. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Meter.Thirteen
open Flare.Focus.Path (state)
set_option Elab.async false

theorem afterOne (n : Nat) (a b : Bool) :
    current n a b (3*boundary n+3)=
      CTS.initial Cycle.program (blank (3*n)++[a,b,true]) := by
  have g := (sent n a b).future 3
  rw [(sizes n).1] at g
  have h := three Write.one (b,a) (blank (3*n)++[a,b])
  rw [List.append_assoc] at h
  exact g.trans h

theorem delay {x : Row} {d : Int} {a b : Bool} {n i : Nat}
    (h : Write.Loaded x d (finish n) (b,a)) (l : i≤n) :
    Shown (run x (Write.duration (i+1))) (Write.site d (i+1)) (!a,!b) := by
  have e : finish n=(Write.command Write.one::flush i)++flush (n-i) := by
    rw [finish,List.cons_append,flush,flush,flush,List.replicate_append_replicate,show i+(n-i)=n by omega]
  rw [e] at h
  have w := h.follow.visible
  change Shown (run x (Write.duration (finish i).length)) (Write.site d (finish i).length)
    (Write.eval (finish i) (b,a)) at w
  rw [(sizes i).2.1,evalFinish] at w
  exact w

theorem visible (n m : Nat) (a b : Bool) (e : Row) {i : Nat} (l : i≤n) :
    let x := install n m a b e
    let j := boundary n+(i+1)
    Shown (run x (Write.duration j)) (Write.site (start n m) j) (!a,!b) := by
  have h := Write.mounted (code n) (initial a b) e m
  rw [show (code n).length=count n from (sizes n).2.2] at h
  have g := Write.Loaded.follow (p:=sends n) (q:=finish n) h
  rw [(sizes n).1,evalSends] at g
  have w := delay g l
  rw [←run_add,show Write.duration (3*n+2)+Write.duration (i+1)=
    Write.duration (boundary n+(i+1)) by unfold Write.duration boundary;omega,
    show Write.site (Write.site (Write.start (count n) m) (3*n+2)) (i+1)=
      Write.site (start n m) (boundary n+(i+1)) by unfold Write.site start boundary;omega] at w
  exact w

theorem delayedEdit (n m : Nat) (a b c d : Bool) (e : Row) {i : Nat} (l : i≤n) :
    let y := modified n m a b c d e
    let j := boundary n+(i+1)
    Shown (y (Write.duration j)) (Write.site (start n m) j) (!c,!d) ∧
    ((∃t,Cycle.alarm y t) ↔ c=true ∧ d=true) := by
  have g := (Write.restart (sends n) (finish n) (initial a b) (d,c) e m).1
  rw [show (sends n++finish n).length=count n from (sizes n).2.2,(sizes n).1] at g
  have w := delay g l
  have r := (edit n m a b c d e).2.2.2.1
  refine ⟨?_,r.trans (criterion n c d)⟩
  dsimp only
  change Shown (run (modified n m a b c d e (Write.duration (boundary n)))
    (Write.duration (i+1))) (Write.site (position n m) (i+1)) (!c,!d) at w
  rw [show Write.site (position n m) (i+1)=Write.site (start n m) (boundary n+(i+1)) by
      unfold position Write.site;omega] at w
  rw [show Write.duration (boundary n+(i+1))=Write.duration (boundary n)+
      Write.duration (i+1) by unfold Write.duration;omega]
  simp only [modified,Write.replay,Write.splice,if_neg (Nat.lt_irrefl _),Nat.sub_self,
    run,Nat.add_sub_cancel_left,if_neg (show ¬Write.duration (boundary n)+Write.duration (i+1)<
      Write.duration (boundary n) by omega)] at w ⊢
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
