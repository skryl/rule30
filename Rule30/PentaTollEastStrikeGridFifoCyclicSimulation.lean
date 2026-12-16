import Rule30.PentaTollEastStrikeGridFifoCyclic

/-! A simulation for every initial word of the two-rule cyclic tag
program. Each original suffix selects its own western schedule.
At handoff all positive multiplicities share the same occupied
packet and western supply. The eastern remainder need not coincide. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cyclic
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

def atSlot (p u : List Bool) (k : Nat) := run ((install p).row u) (524288*k)

theorem finish (p u : List Bool) (k : Nat) (h : tape p k=[]) :
    Plate.alarm.fires (run (atSlot p u k) 69537) := by
  rw [atSlot,←run_add]
  exact (exactTimes _ _ _).mpr ⟨k,rfl,h⟩

theorem nextSlot (p u : List Bool) (k : Nat) :
    run (atSlot p u k) 524288=atSlot p u (k+1) := by
  rw [atSlot,atSlot,←run_add,Nat.mul_succ]

theorem safe (p u : List Bool) (k : Nat) (h : tape p k≠[]) :
    ∀t,t<524288 → ¬Plate.alarm.fires (run (atSlot p u k) t) := by
  intro t l a
  rw [atSlot,←run_add] at a
  obtain ⟨j,d,q⟩ := (exactTimes _ _ _).mp a
  have : j=k := by omega
  exact h (this ▸ q)

def simulation : Simulation (@CTS.next Tag.program) (@CTS.halted Tag.program) Plate.alarm where
  Rel c x := ∃p u k,c=Tag.config k (tape p k) ∧ x=atSlot p u k
  finish := by
    rintro _ _ ⟨p,u,k,rfl,rfl⟩ h
    exact ⟨69537,finish p u k h⟩
  advance := by
    rintro _ _ ⟨p,u,k,rfl,rfl⟩ h
    exact ⟨524288,by decide,⟨p,u,k+1,step h,nextSlot p u k⟩,safe p u k h⟩

theorem init (p u : List Bool) :
    simulation.Rel (CTS.initial Tag.program p) ((install p).row u) := by
  refine ⟨p,u,0,?_,rfl⟩
  rw [start]
  rfl

theorem correct (p u : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial Tag.program p) ↔
      Plate.alarm.eventually ((install p).row u) :=
  simulation.correct (init p u)

theorem criterion (p u : List Bool) (t : Nat) :
    Plate.alarm.fires (run ((install p).row u) t) ↔
      count p p.length=0 ∧ ∃d,t=524288*(p.length+d)+69537 := by
  rw [exactTimes]
  simp only [empty,flag,decide_eq_false_iff_not]
  constructor
  · rintro ⟨k,e,l,h⟩
    exact ⟨by omega,k-p.length,by omega⟩
  rintro ⟨h,d,e⟩
  exact ⟨p.length+d,e,by omega,by omega⟩

theorem listener (p u : List Bool) (t : Nat) :
    Halts CTS.next CTS.halted (CTS.initial Tag.program p) ↔
      ∃v,t≤v ∧ v<max t (524288*p.length)+524288 ∧ Plate.alarm.fires (run ((install p).row u) v) := by
  rw [correct p u]
  constructor
  · rintro ⟨j,f⟩
    have h := ((criterion p u j).mp f).1
    let d := (t+454750)/524288-p.length
    exact ⟨524288*(p.length+d)+69537,by unfold d;omega,by unfold d;omega,
      (criterion p u _).mpr ⟨h,d,rfl⟩⟩
  rintro ⟨v,_,_,f⟩
  exact ⟨v,f⟩

theorem shared (p : List Bool) (a b : Bool) : plan (a::p)=plan (b::p) := by
  funext k
  simp [plan]

theorem packet (p : List Bool) (a : Bool) :
    state (a::p) 0=Stem.packet a false := by
  simp [state,flag,count]

def mounted (p v : List Bool) :=
  controller.row (plan (false::p)) (Stem.packet (v.headD false) false) v.tail

def family (p : List Bool) : Encoding :=
  Append.base (controller.row (plan (false::p)) (Stem.packet false false) [])
    (524288*((false::p).length+1)) (1048576*((false::p).length+1)) (mounted p)

theorem allRows (p u : List Bool) : (family p).row u=mounted p u := by
  have h : controller.Returns (plan (false::p)) (state (false::p) 0) :=
    fun k => (runs (p:=false::p) (controller.seed (plan (false::p)) (state (false::p) 0) []) k).base
  rw [packet] at h
  have d := controller.determined (repeats (false::p)) h
  rw [family,Append.baseRow]
  apply d.encoded (m:=8+u.tail.length) (f:=mounted p) u
  · intro j l
    rw [mounted,Controller.row,Controller.row,if_pos l,if_pos l]
  intro j l
  rw [mounted,Controller.row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem realized (p u : List Bool) (a : Bool) :
    (family p).row (a::u)=(install (a::p)).row u := by
  rw [allRows,mounted,built,packet,shared p a false]
  rfl

theorem difference (p u : List Bool) (j : Int) :
    (family p).row (false::u) j≠(family p).row (true::u) j ↔ j=7 := by
  rw [realized,realized,built,built,packet,packet,shared p true false,Controller.row,Controller.row]
  by_cases l : j<0
  · simp [l,show j≠7 by omega]
  by_cases g : j<8
  · rw [if_neg l,if_neg l,if_pos g,if_pos g]
    have a : ∀i : Fin 8,
        ((Two.Feedback.Five.packet (Stem.packet false false)).testBit i.val≠
         (Two.Feedback.Five.packet (Stem.packet true false)).testBit i.val ↔ i.val=7) :=
      by decide +kernel
    exact (a ⟨j.toNat,by omega⟩).trans (by change j.toNat=7 ↔ j=7;omega)
  simp [l,g,show j≠7 by omega]

theorem control (p u : List Bool) (a : Bool) :
    Halts CTS.next CTS.halted (CTS.initial Tag.program (a::p)) ↔
      Plate.alarm.eventually ((family p).row (a::u)) := by
  rw [realized]
  exact correct _ _

theorem suffix (p q : List Bool) (d : Nat) :
    supply p (p.length+d)=supply q (q.length+d) := by
  have e (k i : Nat) : controller.build (plan p) (p.length+i) k =
      controller.build (plan q) (q.length+i) k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have r (v : List Bool) : plan v (v.length+i)=none := by rw [plan,if_neg (by omega)]
      rw [Controller.build,Controller.build,r,r,Nat.add_assoc,Nat.add_assoc,ih]
  funext j
  rw [supply,supply,Controller.supply,Controller.supply,e]

/-- The quotient forgets the number of generated pairs. Even the full
western half-row and all eight packet cells coincide at the same offset
from handoff whenever the two suffixes have equal occupancy. -/
theorem compressed (p q u v : List Bool) (z : flag p p.length=flag q q.length)
    (d : Nat) (j : Int) (l : j<8) :
    atSlot p u (p.length+d) j=atSlot q v (q.length+d) j := by
  have a := runs (seed p u) (p.length+d)
  have b := runs (seed q v) (q.length+d)
  by_cases h : j<0
  · exact (a.base j h).trans ((congrFun (suffix p q d) j).trans (b.base j h).symm)
  have t : state p (p.length+d)=state q (q.length+d) := by
    rw [state,state,dif_neg (by omega),dif_neg (by omega),fixed (by omega),
      fixed (show q.length≤q.length+d by omega),z,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  rw [t] at a
  rw [atSlot,atSlot,←Int.toNat_of_nonneg (by omega : 0≤j)]
  exact (Stem.sample a j.toNat (by omega)).trans (Stem.sample b j.toNat (by omega)).symm

theorem generated (n : Nat) :
    tape (List.replicate (2*n) true) (2*n)=List.replicate (2*n) true ∧
      count (List.replicate (2*n) true) (2*n)=n := by
  have a (j : Nat) (l : j≤n) : count (List.replicate (2*n) true) (2*j)=j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)=2*j+1+1 by omega,count,count,ih (by omega)]
      simp [active,show ¬(2*j+1)%2=0 by omega,show 2*j<2*n by omega]
  refine ⟨?_,a n (by omega)⟩
  rw [remaining (by simp),size,if_pos (by simp),a n (by omega)]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cyclic
