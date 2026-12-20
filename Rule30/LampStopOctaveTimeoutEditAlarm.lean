import Rule30.LampStopOctaveTimeoutSource
import Rule30.LampStopOctaveTimeoutEdit

/-!
A single diagnostic edit at any chosen stage with at least one
conditional job changes the all-time alarm exactly as substituting that
decision before the jobs. There is no reload of the register or tail.
-/
namespace Rule30.LampStop.Octave.Timeout
open HiddenFollow.Pair (Bits)
open Grid.Revisit.PhaseCounter
open Fork.Fetch (Job)
open HiddenTile.Register (detector)

variable {x : Row} {j : Int} {D t : Nat} {a : Stage} {c : Count}
variable {u v : List Stage} {e : Job} {r : List Job}

theorem split (u v : List Stage) (c : Count) (j : Int) (y : Row) :
    duration (u++v)=duration u+duration v ∧
    distance (u++v)=distance u+distance v ∧
    execute c (u++v)=execute (execute c u) v ∧
    tape j y (u++v)=tape j (tape (j-distance u) y v) u := by
  induction u generalizing j c with
  | nil => simp [duration,distance,execute,tape]
  | cons a u ih =>
    obtain ⟨w,h,b,g⟩ := ih (a.action c) (j-a.distance)
    rw [List.cons_append,duration,duration,distance,distance,execute,execute,tape,tape,w,h,b,g,
      show j-(a.distance+distance u)=j-a.distance-distance u by omega,Nat.add_assoc,Int.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem enter (h : ∀i,i<origin D (u++v) → x i=program D (u++v) i)
    (g : At x (origin D (u++v)) c) :
    At (run x (duration u)) (origin D v) (execute c u) ∧
    ∀i,i<origin D v → run x (duration u) i=program D v i := by
  obtain ⟨_,l,_,b⟩ := split u v c (origin D (u++v)) (Dock.terminal D)
  have m : origin D (u++v)-distance u=origin D v := by unfold origin;rw [l];omega
  rw [m] at b
  have y : ∀i,i<origin D (u++v) → x i=tape (origin D (u++v)) (program D v) u i := by
    intro i z
    rw [h i z,program,b]
    rfl
  have f := through y g
  rwa [m] at f

theorem trigger (h : ∀i,i<origin D (a::v) → x i=program D (a::v) i)
    (g : At x (origin D (a::v)) c) (w : t+duration (a::v)=D)
    (f : a.jobs=e::r) (d : Bool) (s : Nat) :
    run x 1371 (origin D (a::v)-498)=a.latch c ∧
    (detector.fires (run (Stage.edit x (origin D (a::v)) d) s) ↔
      s+(t+1371)=Dock.date D ∧ (execute (a.collect d) v).accept=true) := by
  have m : origin D (a::v)-a.distance=origin D v := by unfold origin;rw [distance];omega
  have y : ∀i,i<origin D (a::v) → x i=a.tape (origin D (a::v)) (program D v) i := by
    intro i z
    rw [h i z,program,tape,m]
    rfl
  obtain ⟨b,z⟩ := Stage.resume y g f d
  rw [m] at b z
  obtain ⟨q,p⟩ := through (v:=v) z b
  rw [duration] at w
  have l := Stage.room f
  rw [show origin D v-distance v=Dock.port D by unfold origin;omega,←run_add,
    show a.duration-1371+duration v=D-(t+1371) by omega] at p q
  refine ⟨Stage.raw y g f,?_⟩
  rw [Sentry.reached (k:=t+1371) (by omega) p,q.raw]
  simp

theorem diagnostic (h : ∀i,i<origin D (u++a::v) → x i=program D (u++a::v) i)
    (g : At x (origin D (u++a::v)) c) (w : t+duration (u++a::v)=D)
    (f : a.jobs=e::r) (d : Bool) (s : Nat) :
    run x (duration u+1371) (origin D (a::v)-498)=a.latch (execute c u) ∧
    (detector.fires (run (Stage.edit (run x (duration u)) (origin D (a::v)) d) s) ↔
      s+(t+duration u+1371)=Dock.date D ∧ (execute (a.collect d) v).accept=true) := by
  obtain ⟨q,p⟩ := enter h g
  rw [run_add]
  rw [(split u (a::v) c 0 x).1] at w
  exact trigger p q (by omega) f d s

namespace Source
variable {q : Bits} {k : Nat}

theorem intervention (h : Delay.Latch.First q k) (w : Bits) (jobs : List Job)
    (u v : List Stage) (f : a.jobs=e::r) (d : Bool) (s : Nat) :
    let x := row q w jobs (u++a::v)
    let D := total jobs (u++a::v)
    let k' := time jobs+duration u
    let j := origin D (a::v)
    run x (k'+1371) (j-498)=a.latch (execute (initial k (w k) jobs) u) ∧
    (detector.fires (run (Stage.edit (run x k') j d) s) ↔
      s+(k'+1371)=Dock.date D ∧ (execute (a.collect d) v).accept=true) := by
  obtain ⟨g,z⟩ := armed h w jobs (u++a::v)
  have b := diagnostic (u:=u) (v:=v) (t:=time jobs) z g rfl f d s
  rw [←run_add,←run_add (row q w jobs (u++a::v)) (time jobs) (duration u),←Nat.add_assoc] at b
  exact b

end Source
end Rule30.LampStop.Octave.Timeout
