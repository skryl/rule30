import Rule30.CompassQueueFlareDriftRelease

/-! Either one-bit change works arbitrarily late on the same moving orbit. The second one acts on the already generated and reread singleton. The stationary receiver needs only a rolling two-sample test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

/-- The same effect by changing just the singleton at the next tick.
Up to and including the preceding beat, this history is unmodified. -/
def child (n t : Nat) :=
  if t<lap n+1 then run bare t else
    run (Copy.flip (run bare (lap n+1)) (rail n+1)) (t-(lap n+1))

theorem fromHere (n : Nat) :
    Copy.flip (run bare (lap n+1)) (rail n+1)=run (board n false false) 1 := by
  rw [run_add,periodic,←cross,received,write]

theorem caught (n t : Nat) (l : lap n+1≤t) :
    child n t=run (board n false false) (t-lap n) := by
  rw [child,if_neg (by omega),fromHere,←run_add,show 1+(t-(lap n+1))=t-lap n by omega]

theorem agrees (n t : Nat) : child n t 2=column (fun _ => true) n false false t := by
  by_cases h : t<lap n
  · rw [child,if_pos (by omega),column,before _ _ _ _ h,unassisted]
  rw [column,release,if_neg h]
  by_cases e : t=lap n
  · subst t
    rw [child,if_pos (by omega),periodic,Nat.sub_self,run,literal,
      if_neg (by unfold rail lap;omega),if_neg (by unfold rail lap;omega)]
  rw [caught n t (by omega)]

theorem singletons (n : Nat) :
    view (run bare (lap n+1)) (rail n+1)=Duet.singleton true ∧
    view (child n (lap n+1)) (rail n+1)=Duet.singleton false ∧
    CTS.halted (view (child n (lap (n+1))) (rail (n+1))) ∧
    First (double (fun t => child n t 2)) (due n) := by
  have u := (payload n true).2.2.2.1
  have v := (payload n false).2.2.2.1
  have q := (afterEmpty (fun _ => true) n
    (a:=false) (b:=false) (Or.inr rfl))
  have e : lap (n+1)=lap n+stamp (Duet.commands false false) := by
    change 286*(n+1)=286*n+286
    omega
  have f : ∀ t,child n t 2=column (fun _ => true) n false false t := agrees n
  refine ⟨?_,?_,?_,?_⟩
  · rw [run_add,periodic];exact u
  · rw [caught _ _ (by omega),show lap n+1-lap n=1 by omega]
    rw [received,write] at v;exact v
  · rw [caught _ _ (by unfold lap;omega),e,rail,
      show lap (n+1)=lap n+stamp (Duet.commands false false) from e]
    have w := q.1
    rw [release,if_neg (by omega)] at w;exact w
  rw [funext f]
  exact q.2.2

theorem openForever (n : Nat) :
    Quiet (trace bare 2) ∧
    view (run bare (lap n)) (rail n)=Duet.start false true ∧
    view (run bare (lap n+1)) (rail n+1)=Duet.singleton true ∧
    Copy.flip (run bare (lap n)) (rail n)=board n false false ∧
    First (double (column (fun _ => true) n false false)) (due n) ∧
    First (double (fun t => child n t 2)) (due n) :=
  ⟨Mill.Socket.neutral,by rw [periodic];exact (payload n true).2.2.1,
    (singletons n).1,by rw [periodic];exact write n false,
    (afterEmpty (fun _ => true) n (a:=false) (b:=false) (Or.inr rfl)).2.2,
    (singletons n).2.2.2⟩

/-- On every ordinary lap the first command reads 01. Its following
singleton writes the full next pair. No original tape symbol remains. -/
theorem fresh (n : Nat) :
    let x := run bare (lap n+1)
    let y := run bare (lap (n+1))
    let c := view x (rail n+1)
    let d := view y (rail (n+1))
    c.tape=[true] ∧ d=CTS.next c ∧ d.tape=Duet.table.rules c.phase ∧
      y (rail (n+1))=true ∧ view (Rule30.step y) (rail (n+1)+1)=Duet.singleton true := by
  dsimp only
  rw [(singletons n).1,(openForever (n+1)).2.1,periodic]
  exact ⟨rfl,rfl,rfl,(payload (n+1) true).1,(payload (n+1) true).2.2.2.1⟩

/-- The unassisted transfer at one tick is exact as a difference of
whole rows, and the station can be entered after any repaired history. -/
theorem any_lap (f : Nat → Bool) (n : Nat) :
    (0<n → Rule30.step (stream f (lap n-1))=bare) ∧
    Copy.flip bare (rail n)=release f n false false (lap n) ∧
    release f n false false (lap n+1)=Copy.flip (run bare 1) (rail n+1) ∧
    First (double (column f n false false)) (due n) ∧
    Quiet (column f n false true) := by
  refine ⟨leading f n,?_,?_,(afterEmpty f n (a:=false) (b:=false) (Or.inr rfl)).2.2,?_⟩
  · rw [release,if_neg (by omega),Nat.sub_self,run]
    exact write n false
  · rw [release,if_neg (by omega),show lap n+1-lap n=1 by omega,←write]
    exact cross n
  exact (verdict f n false true).2 (by rw [Duet.halts];simp)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
