import Rule30.CompassBellApertureSevenSoundPowerSim

/-! Unrestricted binary data in eight-cell slots. A common
clock per length handles all the candidate command counts.
The stationary detector has two sites and no timing input. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open SparseTag (Bits)

theorem family (w : Bits) :
    let n := w.length
    let c := clock w
    let x := wire.row (raw w)
    let k := trial w
    (raw w).length=length n ∧ (wire.data (raw w)).length=widthAt n ∧
      c.Loaded program ∧ c.x=x ∧ c.P=period n ∧ c.E=entry w ∧
      ForwardLoom.Spark.tap c k=origin n ∧
      (∀i<k,run x (start w i) (point w i)=false) ∧
      run x (time w) (origin n+↑(time w))=signal w ∧
      (Two.alarm.eventually x ↔ Halts CTS.next CTS.halted (CTS.initial program (raw w))) ∧
      (Two.alarm.eventually x ↔ Power (number w)) ∧
      (alarmBit.eventually x ↔ Power (number w)) := by
  have g : (wire.data (raw w)).length=widthAt w.length := by
    rw [wire,Shell.width]
    simp only [extracted,strip,pad]
  dsimp only
  rw [literal,geometry]
  exact ⟨full w,g,loaded w,(seed w).2.trans (encoded w).symm,speed w,(seed w).1,
    fixed w,fun _ h => prior w h,read w,(sound w).1,verdict w⟩

theorem positiveRun (w : Bits) (h : Power (number w)) :
    let c := clock w
    let v := code.row w
    let k := trial w
    let u := time w
    (∀i<k,¬CTS.halted (source w i)) ∧ CTS.halted (source w k) ∧
    c.parse (c.row (age w)) (3*k) []=true ∧ start w k=u ∧ point w k=pin w ∧
    run v u (pin w)=true ∧
    (∀i,edited w i≠run v u i ↔ i=pin w) ∧
    (∀j,c.parse (Canal.Fork.viewed c (site w.length (bracket w)) u 0) j []=false) ∧
    ∀j,let F := firstLoss w+1677*j
       u<F ∧ Break (view v j) F ∧ Two.Both (view v j) (F+98) ∧
       Landing.InPhase (view (edited w) j) u ∧ Two.QuietBoth (view (edited w) j) u ∧
       ¬alarmBit.eventually (view (edited w) j) := by
  obtain ⟨a,b,g,t,p,r⟩ := genuine w h
  refine ⟨a,b,g,t,p,r,single w,erased w h,?_⟩
  intro j
  obtain ⟨z,e,y⟩ := receiver w h j
  exact ⟨z,e,y,preserved w h j⟩

theorem negativeRun (w : Bits) (h : ¬Power (number w)) :
    let c := clock w
    let v := code.row w
    (∀i,¬CTS.halted (source w i)) ∧
    (∀j s,c.parse (c.row (age w)) j s=false) ∧
    run v (time w) (pin w)=false ∧
    (∃j p n,p%4=1 ∧ j+4*(n+1)=trial w ∧
      source w j=cfg p (group (n+1)) ∧
      source w (j+1)=cfg (p+1) ((group (n+1)).tail++A) ∧
      start w j<time w ∧ time w<start w (j+1)) ∧
    ∀j,Rings (view v j) ∧ Two.steady (view v j) ∧
      ¬Two.alarm.eventually (view v j) ∧ ¬alarmBit.eventually (view v j) ∧
      Two.alarm.eventually (view (edited w) j) := by
  have a := Bool.eq_false_iff.mpr (fun g => h ((calibrated w).mp g))
  refine ⟨occupied w h,noParse w h,(read w).trans a,crossing w h,?_⟩
  intro j
  obtain ⟨e,y,g,r⟩ := quiet w h j
  have z := switched w j
  rw [a] at z
  exact ⟨e,y,g,r,(Two.switched z).1.mpr rfl⟩

def witness (n d : Nat) := Language.line (top d-2) (n-(top d-2))

theorem atSize (n d : Nat) (l : top d≤n+2) :
    let w := witness n d
    w.length=n ∧ number w=top d ∧ bracket w=d ∧
      trial w=index n d ∧ Power (number w) := by
  have z : 2≤top d := by unfold top;rw [Nat.pow_succ];have := Nat.two_pow_pos d;omega
  have a : (witness n d).length=n := by simp [witness,Language.line];omega
  have b : number (witness n d)=top d := by
    rw [witness,Language.measure,Nat.sub_add_cancel z]
  have c : bracket (witness n d)=d := by
    apply Language.atLevel
    rw [b,Bound,top,Nat.pow_succ];have := Nat.two_pow_pos d;omega
  exact ⟨a,b,c,by rw [trial,a,c],d+1,b⟩

theorem different (n i j : Nat) (h : i<j) (l : top j≤n+2) :
    let u := witness n i
    let v := witness n j
    trial u<trial v ∧ time u≠time v ∧ firstLoss u≠firstLoss v := by
  have z : top i≤top j := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_of_lt h))
  obtain ⟨a,_,_,u,_⟩ := atSize n i (Nat.le_trans z l)
  obtain ⟨b,_,_,v,_⟩ := atSize n j l
  have t : trial (witness n i)<trial (witness n j) := by
    rw [u,v]
    unfold index commands
    unfold top at z
    omega
  have g : witness n i≠witness n j := fun e => Nat.ne_of_lt t (congrArg trial e)
  exact ⟨t,fun r => g (separate (a.trans b.symm) (.inl r)),
    fun r => g (separate (a.trans b.symm) (.inr r))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
