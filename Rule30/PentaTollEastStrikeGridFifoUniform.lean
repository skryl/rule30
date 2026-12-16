import Rule30.PentaTollEastStrikeGridFifoSpool

/-! One CTS certificate for both appendants of [11, empty] and every
finite initial tape. Two fixed sites show every live head, including
all generated symbols. The alarm occurs after the first empty boundary,
with at most six additional occurrences during the remaining Grid slots. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Uniform
open Two.Feedback.Five (Held)
open Cyclic (tape flag)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 680

def job (w : List Bool) : Spool.Job Cyclic.Command where
  c := Cyclic.controller
  plan := Cyclic.plan w
  state := Cyclic.state w
  report := Cyclic.report w
  size := Spool.limit w.length

def encoding := Spool.code job
def atSlot (w : List Bool) (k : Nat) := run (encoding.row w) (524288*k)
def read (x : Row) := x (-1) || x 7

variable {w : List Bool} {k : Nat}

theorem valid (w : List Bool) : (job w).Valid := by
  intro k _ x y h
  change Held x (Cyclic.load (Cyclic.plan w k) y) (Cyclic.state w k) at h
  refine ⟨(Cyclic.cycle w k h).1,?_⟩
  intro e
  have l := ((Cyclic.empty w k).mp ((Cyclic.vacant w k).mp e)).1
  rw [Cyclic.plan,if_neg (by omega),Cyclic.load,Cyclic.state,dif_neg (by omega)] at h
  exact Plate.regular h

theorem built (w : List Bool) : encoding.row w=(job w).row :=
  Spool.installed w (valid w) (Spool.enough w.length).2.2

theorem east (w : List Bool) (i : Int) (l : 8≤i) :
    encoding.row w i=decide (i=8) := by rw [built,Spool.Job.east _ _ l]

theorem bound (w : List Bool) : w.length<(job w).size ∧ (job w).size≤w.length+7 :=
  ⟨(Spool.enough _).1,(Spool.enough _).2.1⟩

theorem lengths (w : List Bool) :
    encoding.left.bits.length=728 ∧ encoding.right.bits=[false] ∧
    (encoding.data w).length≤34603008*(w.length+7)+824 := by
  simp only [encoding,Spool.code,Anchor.encode,HiddenTile.Siren.period,List.length_ofFn]
  refine ⟨trivial,trivial,?_⟩
  unfold Anchor.cut HiddenTile.Siren.base Spool.Job.date
  have e := bound w
  omega

theorem same (w : List Bool) (k : Nat) : atSlot w k=(job w).slot k := by rw [atSlot,built];rfl

theorem exactTimes (w : List Bool) (t : Nat) :
    Plate.alarm.fires (run (encoding.row w) t) ↔
      ∃k,k<(job w).size ∧ t=524288*k+69537 ∧ tape w k=[] := by
  rw [built,(valid w).exact]
  simp only [←Cyclic.vacant]
  rfl

theorem criterion (w : List Bool) (t : Nat) :
    Plate.alarm.fires (run (encoding.row w) t) ↔
      Cyclic.count w w.length=0 ∧ ∃k,w.length≤k ∧ k<(job w).size ∧ t=524288*k+69537 := by
  rw [exactTimes]
  simp only [Cyclic.empty,flag,decide_eq_false_iff_not]
  constructor
  · rintro ⟨k,l,a,b,c⟩
    exact ⟨by omega,k,b,l,a⟩
  rintro ⟨e,k,b,l,a⟩
  exact ⟨k,l,a,b,by omega⟩

theorem pin (c : Cyclic.Command) (y : Row) : Cyclic.load c y (-1)=false := by
  rcases c with _|⟨(_|_),b⟩ <;> rfl

theorem registers (l : k<(job w).size) :
    atSlot w k (-1)=false ∧ atSlot w k 7=(tape w k).headD false ∧
      (Stem.vacant (atSlot w k)=true ↔ tape w k=[]) := by
  rw [same]
  have r := (valid w).runs (Nat.le_of_lt l)
  have a := r.base (-1) (by decide)
  rw [Spool.Job.stock,show (job w).size-k=(job w).size-(k+1)+1 by omega,Spool.roll] at a
  exact ⟨a.trans (pin _ _),(Stem.sample r 7 (by decide)).trans (Cyclic.head w k),
    by rw [((valid w).each l).1.register];exact Cyclic.vacant _ _⟩

theorem head (w : List Bool) (k : Nat) (live : tape w k≠[]) :
    read (atSlot w k)=(tape w k).headD false := by
  by_cases l : k<(job w).size
  · rw [read,(registers l).1,Bool.false_or,(registers l).2.1]
  have h := (bound w).1
  have z : flag w w.length=true := by
    rw [Ne,Cyclic.empty] at live
    cases e : flag w w.length <;> simp [e] at live ⊢ <;> omega
  rw [read,same,(valid w).terminal (by omega),Bool.true_or,Cyclic.headAfter (by omega),
    Cyclic.fixed (by omega),z]

theorem difference (w : List Bool) (i : Int) :
    encoding.row (false::w) i≠encoding.row (true::w) i ↔ i=7 := by
  rw [built,built]
  have shared : (job (false::w)).stock 0=(job (true::w)).stock 0 := by
    change Spool.roll Cyclic.controller (Cyclic.plan (false::w)) 0 _=
      Spool.roll Cyclic.controller (Cyclic.plan (true::w)) 0 _
    rw [Cyclic.shared w false true]
    rfl
  rw [Spool.Job.row,Spool.Job.row,shared]
  change Spool.plant (Cyclic.state (false::w) 0) _ i≠Spool.plant (Cyclic.state (true::w) 0) _ i ↔ _
  rw [Cyclic.packet,Cyclic.packet,Spool.plant,Spool.plant]
  by_cases l : i<0
  · simp [l,show i≠7 by omega]
  by_cases h : i<8
  · rw [if_neg l,if_neg l,if_pos h,if_pos h]
    have a : ∀j : Fin 8,
        ((Two.Feedback.Five.packet (Stem.packet false false)).testBit j.val≠
         (Two.Feedback.Five.packet (Stem.packet true false)).testBit j.val ↔ j.val=7) :=
      by decide +kernel
    exact (a ⟨i.toNat,by omega⟩).trans (by change i.toNat=7 ↔ i=7;omega)
  simp [l,h,show i≠7 by omega]

theorem safe (h : tape w k≠[]) (t : Nat) (l : t<524288) :
    ¬Plate.alarm.fires (run (atSlot w k) t) := by
  rw [atSlot,←run_add,exactTimes]
  rintro ⟨j,_,e,g⟩
  exact h ((show j=k by omega) ▸ g)

theorem allowed (h : tape w k≠[]) : k+1≤w.length ∨ flag w w.length=true := by
  rw [Ne,Cyclic.empty] at h
  cases e : flag w w.length <;> simp [e] at h ⊢ <;> omega

def simulation : Simulation (@CTS.next Tag.program) (@CTS.halted Tag.program) Plate.alarm where
  Rel c x := ∃w k,(k≤w.length ∨ flag w w.length=true) ∧
    c=Tag.config k (tape w k) ∧ x=atSlot w k
  finish := by
    rintro _ _ ⟨w,k,l,rfl,rfl⟩ (h : tape w k=[])
    have e := (Cyclic.empty _ _).mp h
    have u := (bound w).1
    refine ⟨69537,?_⟩
    rw [atSlot,←run_add,exactTimes]
    exact ⟨k,by rcases l with l|l;omega;rw [l] at e;exact False.elim (Bool.false_ne_true e.2.symm),rfl,h⟩
  advance := by
    rintro _ _ ⟨w,k,_,rfl,rfl⟩ (h : tape w k≠[])
    exact ⟨524288,by decide,⟨w,k+1,allowed h,Cyclic.step h,by
      rw [atSlot,atSlot,←run_add,Nat.mul_succ]⟩,safe h⟩

def certificate : CTS.Certificate Tag.program where
  encoding := encoding
  detector := Plate.alarm
  sim := simulation
  init w := by
    refine ⟨w,0,.inl (Nat.zero_le _),?_,rfl⟩
    rw [Cyclic.start]
    rfl

theorem correct (w : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial Tag.program w) ↔
      Plate.alarm.eventually (encoding.row w) :=
  certificate.correct w

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Uniform
