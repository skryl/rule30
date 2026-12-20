import Rule30.TrackSpoolLineChange

/-! Align the fixed detector with the actual first empty X pass.
A single generated candidate X1 controls all later observations of
the queue and the first alarm. The distance is chosen solely from d.
On a repaired host the silence claim runs through that deadline. -/
namespace Rule30.TrackSpool.Line
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1000000

def target (d : Nat) := index d (stop d) false
def center (d : Nat) := (10:Int)*↑(Front.age (target d))+2
def deadline (d : Nat) := clock d (stop d) false
def seed (d : Nat) (b : Bool) := Front.initial (center d) b
def Verdict (x : Row) (t : Nat) (b : Bool) :=
  (∀ i<t,¬Pulse.hit (run x i)) ∧ (Pulse.hit (run x t) ↔ b=false)

variable {x : Row} {d j t : Nat} {b : Bool}

theorem still (p : Front.Contact x true) (k : Nat) :
    Front.Contact (Loop.frame x k) true := by
  induction k with
  | zero => rw [show Loop.frame x 0=x by funext i;simp [Loop.frame,run]];exact p
  | succ k ih => rw [Loop.frame_succ];exact (Front.prepare ih).toContact

theorem left (p : Front.Contact x true) (k : Nat) (i : Int) (q : i+k<0) :
    run x k i=run (Pulse.base 0) k i := by
  induction k generalizing i with
  | zero =>
    rw [run,run]
    rcases show i< -2 ∨ i= -2 ∨ i= -1 by omega with h|rfl|rfl
    · exact p.left i h
    · exact p.value
    exact p.wall
  | succ k ih => rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem noEarlier (p : Front.Port x (↑d+2) true) (q : t≤3*d) :
    ¬Pulse.hit (run x t) := by
  let i : Int := ↑(t/3)-(↑d+2)
  have a := still p (t/3)
  have r : i+↑(t%3:Nat)<0 := by unfold i;omega
  have e : ¬Pulse.mark (run (Loop.frame (Pulse.atSite x (↑d+2)) (t/3)) (t%3)) i := by
    rw [Pulse.mark,left a _ _ (by omega),left a _ _ (by omega),left a _ _ r]
    exact Pulse.quiet _ _ _
  simp only [Pulse.mark,Loop.frame_run,Pulse.translated] at e
  rw [show 3*(t/3)+t%3=t by omega,
    show ↑d+2+(i-2-↑(t/3:Nat))=0-2 by unfold i;omega,
    show ↑d+2+(i-1-↑(t/3:Nat))=0-1 by unfold i;omega,
    show ↑d+2+(i-↑(t/3:Nat))=0 by unfold i;omega] at e
  exact e

theorem prediction (g : Front.Port x (↑d+2) b) : Verdict x (3*d) b := by
  cases b
  · have p := Pulse.first (d:=d) (Front.marker g)
    exact ⟨p.2,fun _ => rfl,fun _ => p.1⟩
  exact ⟨fun _ l => noEarlier g (Nat.le_of_lt l),
    fun h => False.elim (noEarlier g (Nat.le_refl _) h),fun h => by contradiction⟩

theorem scheduled (d : Nat) (b : Bool) : Verdict (seed d b) (deadline d) b := by
  have p := (Front.installed (center d) b).1
  rw [center,show (10:Int)*↑(Front.age (target d))=↑(10*Front.age (target d):Nat) by omega] at p
  rw [show deadline d=3*(10*Front.age (target d)) by
    unfold target deadline clock Front.stamp;omega]
  exact prediction p

theorem switched (d : Nat) (b a : Bool) (q : j<stop d) :
    Verdict (patch (center d) d j b a) (deadline d-clock d j false) a := by
  have g := (Depth.set (Depth.installed (center d) (index d j false) b) a).2
  have h : index d j false<target d := after d (Or.inl q)
  have l := Front.ordered h
  let m := 10*(Front.age (target d)-Front.age (index d j false))
  rw [show Front.edge (center d) (index d j false)=↑m+2 by unfold Front.edge center m;omega] at g
  have e : deadline d-clock d j false=3*m := by
    change 30*Front.age (target d)-30*Front.age (index d j false)=3*m
    unfold m;omega
  rw [e]
  exact prediction g

theorem blank (z : Int) : Front.initial z true=Pulse.base z := by
  funext i
  rw [Front.initial,Window.setAt]
  split
  · rw [Pulse.base,decide_eq_true (by omega)]
  rfl

theorem silence (d t : Nat) : ¬Pulse.hit (run (seed d true) t) := by
  rw [seed,blank];exact Pulse.quiet _ _ _

theorem signal (d : Nat) (b : Bool) :
    Lanes.signal.eventually (seed d b) ↔ Halts CTS.next CTS.halted (source d b) := by
  rw [halt]
  constructor
  · rintro ⟨t,h⟩
    cases b
    · rfl
    exact False.elim (silence d t ((Lanes.detects _).mp h))
  intro h
  exact ⟨deadline d,(Lanes.detects _).mpr ((scheduled d b).2.mpr h)⟩

theorem together (d : Nat) (b a : Bool) (q : j<stop d) :
    let z := center d
    let u := patch z d j b a
    let t := deadline d-clock d j false
    (∀ k y,Depth.Future j k y →
      read (run u (clock d k y-clock d j false)) z d k y=
        iterateSource CTS.next (source d a) (Code.elapsed (source d a) (2*k+y.toNat))) ∧
    (∀ i<t,¬Lanes.signal.fires (run u i)) ∧
    (Lanes.signal.fires (run u t) ↔ (read (run u t) z d (stop d) false).tape=[]) := by
  dsimp only
  have p := switched d b a q
  refine ⟨fun _ _ h => causal _ _ _ _ h,fun _ h f => p.1 _ h ((Lanes.detects _).mp f),?_⟩
  have e := causal (center d) d b a (j:=j) (k:=stop d) (y:=false) (Or.inl q)
  rw [Code.source] at e
  change Lanes.signal.fires _ ↔
    (read (replay (center d) d j b a (stop d) false) (center d) d (stop d) false).tape=[]
  rw [Lanes.detects,p.2,e,empty,and_iff_left (Nat.le_refl _)]

end Rule30.TrackSpool.Line
