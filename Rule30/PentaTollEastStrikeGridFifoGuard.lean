import Rule30.PentaTollEastStrikeGridFifoAdmission
import Rule30.PentaTollEastStrikeGridFifoBridge

/-! A physical startup guard. It ignores every pickup for a fixed
number of complete 11 → 1 → 11 cycles. After the guard, the whole
orbit equals a Drain installation on the evolved eastern word. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Guard
open Admission (Command)
open DoubleRelay.Bobbin
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 650

def plan (m k : Nat) : Command := if k<2*m then Admission.off else Admission.allow
def install (m : Nat) := Admission.install (plan m) (2*m) 1
def elapsed (m : Nat) := 1048576*m

theorem repeats (m : Nat) : Controller.Repeats (plan m) (2*m) 1 :=
  ⟨by decide,fun i l => by rw [plan,plan,if_neg (by omega),if_neg (by omega)]⟩

theorem east (m : Nat) (u : List Bool) (j : Int) (l : 8≤j) :
    (install m).row u j=u[(j-8).toNat]?.getD false := Admission.east (repeats m) u j l

theorem mute (m j : Nat) (l : j<m) (b : Bool) :
    Admission.apply (plan m (2*j+1)) b=false := by
  rw [plan,if_pos (by omega)]
  cases b <;> rfl

theorem cycling (x : Row) (m j : Nat) (l : j≤m) :
    Admission.state (plan m) x (2*j)=3 ∧ Admission.state (plan m) x (2*j+1)=1 := by
  have odd (a : Nat) (h : Admission.state (plan m) x a=3) :
      Admission.state (plan m) x (a+1)=1 := by
    rw [Admission.state,h]
    exact (by decide +kernel : ∀b,advance 3 b=1) _
  induction j with
  | zero => exact ⟨rfl,odd _ rfl⟩
  | succ j ih =>
    have e : Admission.state (plan m) x (2*(j+1))=3 := by
      rw [show 2*(j+1)=2*j+1+1 by omega,Admission.state,(ih (by omega)).2,mute _ _ (by omega)]
      rfl
    exact ⟨e,odd _ e⟩

theorem active {m k : Nat} {x : Row} (h : Admission.word (plan m) x k=[]) : 2*m<k := by
  apply Classical.byContradiction
  intro a
  have z := cycling x m (k/2) (by omega)
  by_cases p : k%2=0
  · rw [Admission.word,show k=2*(k/2) by omega,z.1] at h
    exact (by decide : contents 3≠[]) h
  rw [Admission.word,show k=2*(k/2)+1 by omega,z.2] at h
  exact (by decide : contents 1≠[]) h

theorem western (m : Nat) : Admission.supply (plan m) (2*m)=Drain.supply 0 := by
  have f (n i j : Nat) (l : 2*m≤i) : Admission.controller.build (plan m) i n=
      Drain.controller.build program j n := by
    induction n generalizing i j with
    | zero => rfl
    | succ n ih =>
      rw [Controller.build,Controller.build,ih _ (j+1) (by omega)]
      have a : plan m i=Admission.allow := if_neg (by omega)
      rw [a]
      rfl
  funext j
  simp only [Admission.supply,Drain.supply,Controller.supply,f _ _ 0 (Nat.le_refl _)]

theorem restored (m : Nat) (u : List Bool) :
    Held (run ((install m).row u) (elapsed m)) (Drain.supply 0) (Bell.packet 3) := by
  have r := Admission.runs (Admission.seed (repeats m) u) (2*m)
  rw [(cycling _ m m (Nat.le_refl _)).1,western,show 524288*(2*m)=elapsed m by unfold elapsed;omega] at r
  exact r

/-- A finite suffix of the actual row, read only in the proof. -/
def residual (m : Nat) (u : List Bool) : List Bool :=
  List.ofFn fun i : Fin (u.length+elapsed m) =>
    run ((install m).row u) (elapsed m) (8+↑i.val)

theorem blank (m : Nat) (u : List Bool) (k : Nat) (j : Int) (l : 8+↑u.length+↑k≤j) :
    run ((install m).row u) k j=false := by
  induction k generalizing j with
  | zero =>
    rw [run,east _ _ _ (by omega),List.getElem?_eq_none (by omega)]
    rfl
  | succ k ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem restart (m : Nat) (u : List Bool) :
    run ((install m).row u) (elapsed m)=Drain.install.row (residual m u) := by
  have a := restored m u
  have b := Drain.seed (residual m u)
  funext j
  by_cases l : j<0
  · exact (a.base _ l).trans (b.base _ l).symm
  by_cases c : j<8
  · have e := (a.data j.toNat (by omega)).symm.trans (b.data j.toNat (by omega))
    rwa [show 0+(j.toNat:Int)=j by omega] at e
  rw [Drain.east _ _ (by omega)]
  by_cases g : (j-8).toNat<u.length+elapsed m
  · simp [residual,g,show 8+max (j-8) 0=j by omega]
  rw [List.getElem?_eq_none (by simp [residual];omega),blank m u _ _ (by omega)]
  rfl

theorem shift (m : Nat) (x : Row) (k : Nat) :
    Admission.state (plan m) x (2*m+k)=held (run x (elapsed m)) k := by
  induction k with
  | zero => exact (cycling x m m (Nat.le_refl _)).1
  | succ k ih =>
    rw [←Nat.add_assoc,Admission.state,ih,held,plan,if_neg (by omega),pickup,pickup,←run_add,
      show elapsed m+(524288*k+69108)=524288*(2*m+k)+69108 by unfold elapsed;omega]
    exact congrArg _ ((by decide : ∀b,Admission.apply Admission.allow b=b) _)

theorem pulse (m : Nat) (u : List Bool) (t : Nat) :
    Sparse.probe ((install m).row u) t ↔
      ∃s,t=elapsed m+s ∧ Sparse.probe (Drain.install.row (residual m u)) s := by
  have same := restart m u
  unfold install at same
  refine (Admission.pulse (repeats m) u t).trans ?_
  constructor
  · rintro ⟨k,d,q⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (active q))
    refine ⟨524288*j+70515,by unfold elapsed;omega,(Drain.pulse _ _).mpr ⟨j,rfl,?_⟩⟩
    rw [Admission.word,shift,same] at q
    exact q
  rintro ⟨s,d,p⟩
  obtain ⟨j,e,q⟩ := (Drain.pulse _ _).mp p
  refine ⟨2*m+j,by unfold elapsed at d;omega,?_⟩
  rw [Admission.word,shift,same]
  exact q

theorem quiet (m : Nat) (u : List Bool) (t : Nat) (l : t<elapsed m+1643379) :
    ¬Sparse.probe ((install m).row u) t := by
  intro h
  obtain ⟨s,d,a⟩ := (pulse m u t).mp h
  obtain ⟨j,e,q⟩ := (Drain.pulse _ _).mp a
  obtain ⟨n,_,b⟩ := Bridge.earlier q
  omega

/-- Every singleton pickup whose full cone fits the common
672987-letter header is in the forced-low part of this program. -/
theorem header (j : Nat) (l : 524288*(2*j+1)+69108+168<12+16*672987) (b : Bool) :
    Admission.apply (plan 10 (2*j+1)) b=false := mute _ _ (by omega) b

/-- The raw input requirement starts at the end of the guard.
Time in Delivery is relative to that point in the orbit. -/
theorem after {P w : List Bool} {H : Prop}
    (e : DoubleRelay.Bobbin.Track.Latch.Emitter P w H) (m : Nat) (u : List Bool)
    (h : Bridge.Delivery (DoubleRelay.Bobbin.Track.Latch.table P) (Weave.input w)
      (run ((install m).row u) (elapsed m))) (t : Nat) :
    (∃v,t≤v ∧ Sparse.probe ((install m).row u) v) ↔ H := by
  rw [restart] at h
  have r := (Bridge.after e (residual m u) h t).1
  constructor
  · rintro ⟨v,_,a⟩
    obtain ⟨s,_,g⟩ := (pulse m u v).mp a
    exact (Bridge.both e _ h).1.mp ⟨s,g⟩
  intro yes
  obtain ⟨s,d,a⟩ := r.mpr yes
  exact ⟨elapsed m+s,by omega,(pulse m u _).mpr ⟨s,rfl,a⟩⟩

def mounted (m : Nat) := TrackLyric.Release.mount (install m)

theorem literal (m : Nat) (aux : List Bool → List Bool) (u : List Bool) :
    TrackLyric.Sender.East ((mounted m aux).row u) u (aux u) := by
  rw [mounted,TrackLyric.Release.mountRow]
  exact east m (TrackLyric.Sender.patch u (aux u))

theorem cm2 (m : Nat) (p : Two.CM.Table) (s : Two.CM.State) (aux : List Bool → List Bool)
    (h : Bridge.Delivery DoubleRelay.Bobbin.Track.Latch.Fixed.program (TrackLyric.Sender.input p s)
      (run ((mounted m aux).row (TrackLyric.Sender.input p s)) (elapsed m))) (t : Nat) :
    (∃v,t≤v ∧ Sparse.probe ((mounted m aux).row (TrackLyric.Sender.input p s)) v)
      ↔ Two.CM.Terminates p s := by
  have e := DoubleRelay.Bobbin.Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  rw [mounted,TrackLyric.Release.mountRow] at h ⊢
  exact (after e m _ h t).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Guard
