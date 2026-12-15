import Rule30.CompassGrowthCounterTableFastScan

/-!
A uniform observer for the ordinary orbit and one-site interventions.
The ordinary orbit always passes the short suffix check. The other
path remains valid for every future instruction if the check fails.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Ruler (frame add)
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k)

def cost (u : Window) := 1+jump p (post u)
def follow (u : Window) := move p (post u)
def state (u : Window) := iterateSource (follow p) u

def elapsed (u : Window) : Nat → Nat
  | 0 => 0
  | n+1 => cost p u+elapsed (follow p u) n

def Synced (u : Window) := u.width%2=0 ∧ u.data=origin (u.width/2)

theorem follows (u : Window) :
    (follow p u).data=frame u.data (cost p u) := by
  rw [cost,add]
  rfl

theorem mounted (c : State k) : Synced (initial p c) := by
  have a : (initial p c).width=(initial p c).bound :=
    measured (ready p (w:=0) Scale.Fresh.single c) (Nat.le_refl _)
  rw [Synced,a]
  let t := waitFor p Rule30.Counter.one 0 c
  change (0+2*t)%2=0 ∧ origin t=origin ((0+2*t)/2)
  rw [show (0+2*t)/2=t by omega]
  exact ⟨by omega,rfl⟩

variable {p} {c : State k} {u : Window}

theorem Synced.later (h : Synced u) (a : Ready u.data (-↑u.width)) (t : Nat) :
    Synced ⟨frame u.data t,u.width+2*t⟩ := by
  let v := Window.mk (frame u.data t) (u.width+2*t)
  have b := a.after t
  rw [show -(u.width:Int)-2*↑t= -↑(u.width+2*t:Nat) by omega] at b
  have e : v.width=u.width+2*t := measured b (Nat.le_refl _)
  obtain ⟨f,g⟩ := h
  change Synced v
  rw [Synced,e]
  refine ⟨by omega,?_⟩
  change frame u.data t=_
  rw [g,show (u.width+2*t)/2=u.width/2+t by omega,origin,origin,add]

theorem post_ready (h : Holds p c u) : Ready (post u).data (-↑(post u).width) := by
  have e := h.select (signal p u)
  rw [unchanged] at e
  exact e.1

theorem advance (h : Holds p c u) :
    0<cost p u ∧ Holds p (Two.step p c) (follow p u) := by
  have a := advanced p (post u) (post_ready h)
  rw [h.step.2.2.2.1] at a
  exact ⟨by unfold cost;omega,a⟩

theorem trajectory (h : Holds p c u) (n : Nat) :
    let v := state p u n
    let t := elapsed p u n
    Holds p (source p c n) v ∧ v.data=frame u.data t ∧ n≤t := by
  induction n generalizing u c with
  | zero => exact ⟨h,(Ruler.origin _).symm,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨l,a⟩ := advance h
    obtain ⟨b,e,g⟩ := ih a
    refine ⟨b,?_,?_⟩
    · rw [elapsed,add,←follows];exact e
    rw [elapsed];omega

theorem schedule (h : Holds p c u) (n : Nat) :
    0<cost p (state p u n) ∧
      elapsed p u n+cost p (state p u n)=elapsed p u (n+1) := by
  refine ⟨(advance (trajectory h n).1).1,?_⟩
  induction n generalizing u c with
  | zero => simp [elapsed,state,iterateSource]
  | succ n ih =>
    have e := ih (advance h).2
    change elapsed p u (n+1)+cost p (state p (follow p u) n)=elapsed p u (n+1+1)
    rw [elapsed,Nat.add_assoc,e]
    rfl

theorem stays (h : Holds p c u) (a : Synced u) (n : Nat) :
    Synced (post (state p u n)) := by
  induction n generalizing u c with
  | zero =>
    obtain ⟨_,g⟩ := h
    exact a.later g.ready 1
  | succ n ih =>
    apply ih (advance h).2
    have b : Synced (post u) := by
      obtain ⟨_,g⟩ := h
      exact a.later g.ready 1
    exact b.later (post_ready h) _

theorem loop (p : Program k) (c : State k) (n : Nat) :
    let u := initial p c
    let v := state p u n
    let z := post v
    let d := source p c n
    z.data=frame ((code p).row (input c)) (elapsed p u n+1) ∧
      accepts p z=true ∧ read p v=d ∧ report p z=d ∧ bit p z=expected p d ∧
      (alarm p z=true ↔ Two.stopped p d) ∧
      relay p z=source p c (n+1) ∧
      0<cost p v ∧ elapsed p u n+cost p v=elapsed p u (n+1) := by
  have h := installed p c
  obtain ⟨a,e,_⟩ := trajectory h n
  obtain ⟨f,g⟩ := stays h (mounted p c) n
  obtain ⟨r,b,z,s,_⟩ := a.step
  refine ⟨?_,aligned p _ f g,a.readout,r,b,z,?_,schedule h n⟩
  · rw [prepare,add,←e];rfl
  rw [source,Stop.successor];exact s

theorem equivalent (p : Program k) (c : State k) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n, alarm p (post (state p (initial p c) n))=true := by
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n,(loop p c n).2.2.2.2.2.1.mpr e⟩
  rintro ⟨n,e⟩
  exact ⟨n,(loop p c n).2.2.2.2.2.1.mp e⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
