import Rule30.TagRelayHeadStream

/-! The command selected for the first post-eight phase 3 is the only
one that sends label 0 to label 2. Its fixed launch words therefore
test actual emptiness, even on histories starting with three zeros. -/
namespace Rule30.TagRelay.Head.Stream
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix (Control)
open Ivy.Fifo (Word)

def target := readMap 9
def alarm := Scope.alarm target
def heard := Scope.heard target
def scheduled (ds : Word) (k : Nat) := ∃j,k=startOf ds+9+6*j
def hit (a b c : Bool) (ds : Word) (t : Nat) := ∃k,t=anchor k ∧ scheduled ds k ∧ source a b c ds k=[]

variable {x : Row} {ds : Word} {a b c : Bool} {k t : Nat}

theorem isolated (ds : Word) : Scope.singled target (control ds) := by
  intro j l
  have d := congrFun l 0
  rw [control] at d ⊢
  by_cases a : j<3
  · rw [if_pos a] at d
    exact False.elim ((by decide : (rotate.next 0)≠2) d)
  rw [if_neg a] at d ⊢
  by_cases b : j<startOf ds
  · rw [if_pos b] at d
    exact False.elim ((by decide : (0:Value)≠2) d)
  rw [if_neg b] at d ⊢
  have v : ∀m : Mode,advance m 0=2 → m=9 := by decide
  rw [v _ d]
  rfl

theorem target_iff (ds : Word) (k : Nat) : control ds k=target ↔ scheduled ds k := by
  constructor
  · intro u
    have e : (control ds k).next 0=2 := by rw [u];rfl
    rw [control] at e
    split at e
    · contradiction
    split at e
    · exact False.elim ((by decide : (0:Value)≠2) e)
    have v : ∀m : Mode,advance m 0=2 → m=9 := by decide
    have d : mode (k-startOf ds)=9 := v _ e
    rw [mode] at d
    split at d
    · have h := congrArg Fin.val d
      dsimp at h
      omega
    have y : (k-startOf ds)%6=3 :=
      (by decide : ∀j : Fin 6,([11,11,8,9,10,8] : List Mode)[j.val]! = 9 → j.val=3)
        ⟨_,Nat.mod_lt _ (by decide : 0<6)⟩ d
    exact ⟨(k-startOf ds-9)/6,by omega⟩
  rintro ⟨j,rfl⟩
  rw [Nat.add_assoc,suffix,mode,dif_neg (by omega),show (9+6*j)%6=3 by omega]
  rfl

theorem onSchedule (h : scheduled ds k) : startOf ds≤k := by
  obtain ⟨j,rfl⟩ := h
  omega

theorem Loaded.spatial (g : Loaded x a b c ds) (h : older ds) (t : Nat) :
    alarm.fires (run x t) ↔ hit a b c ds t := by
  rw [alarm,Scope.spatial_iff g (isolated ds)]
  apply exists_congr
  intro m
  rw [equiv,Nat.zero_add,target_iff,mem.zero,empty _ _ _ h]
  by_cases u : scheduled ds m
  · simp [u,Nat.not_lt_of_ge (onSchedule u)]
  simp [u]

theorem Loaded.column (g : Loaded x a b c ds) (t : Nat) :
    heard x t ↔ alarm.fires (run x t) := by
  rw [heard,alarm,Scope.spatial_iff g (isolated ds),Scope.temporal_iff g (isolated ds)]

theorem Loaded.stop (g : Loaded x a b c ds) (h : older ds)
    (z : alarm.fires (run x t)) : ∃k,t=anchor k ∧ source a b c ds k=[] := by
  obtain ⟨j,e,_,b⟩ := (g.spatial h t).mp z
  exact ⟨j,e,b⟩

theorem Loaded.due (g : Loaded x a b c ds) (h : older ds) (z : source a b c ds k=[]) :
    ∃t,anchor k≤t ∧ t≤anchor (k+9) ∧ alarm.fires (run x t) := by
  have l : startOf ds≤k := Nat.le_of_not_gt (fun w => nonempty _ _ _ _ w z)
  let r := (k-startOf ds-4)/6
  let m := startOf ds+9+6*r
  have u : k≤m ∧ m≤k+9 := by unfold m r;omega
  have a : source a b c ds m=[] := Stock.stays z u.1
  exact ⟨anchor m,by unfold anchor period;omega,by unfold anchor period;omega,
    (g.spatial h _).mpr ⟨m,rfl,⟨r,rfl⟩,a⟩⟩

def Related (q : CTS.Config program) (x : Row) :=
  ∃z a b c ds k,older ds ∧ Loaded z a b c ds ∧
    q=Ivy.Fifo.config program (seed a b c ds) k ∧ x=Home.orbit z k

def simulation : Simulation (@CTS.next program) (@CTS.halted program) alarm where
  Rel := Related
  finish := by
    rintro _ _ ⟨z,a,b,c,ds,k,d,g,rfl,rfl⟩ h
    obtain ⟨t,l,_,q⟩ := g.due d (k:=k) h
    refine ⟨t-period*k,?_⟩
    rw [Home.orbit,←run_add,Nat.add_sub_of_le (show period*k≤t by unfold anchor at l;omega)]
    exact q
  advance := by
    rintro _ _ ⟨z,a,b,c,ds,k,d,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨z,a,b,c,ds,k+1,d,g,(Ivy.Fifo.config.succ program _ k).symm,?_⟩,?_⟩
    · rw [Home.orbit,Home.orbit,Nat.mul_succ,run_add]
    intro j l v
    rw [Home.orbit,←run_add] at v
    obtain ⟨u,e,q⟩ := g.stop d v
    have r : k=u := by unfold anchor period at *;omega
    exact h (r.symm ▸ q : source a b c ds k=[])

theorem Loaded.init (g : Loaded x a b c ds) (h : older ds) :
    simulation.Rel (CTS.initial program (seed a b c ds)) x :=
  ⟨x,a,b,c,ds,0,h,g,rfl,by rw [Home.orbit,Nat.mul_zero,run]⟩

theorem family (h : older ds) :
    ∃e : Encoding,∀a b c : Bool,
      let x := e.row [a,b,c]
      Loaded x a b c ds ∧ simulation.Rel (CTS.initial program (seed a b c ds)) x ∧
      (Halts CTS.next CTS.halted (CTS.initial program (seed a b c ds)) ↔ alarm.eventually x) ∧
      (∀k,Stock.pin x k=showHead (source a b c ds k) ∧
        source a b c ds (k+1)=Permit.issue (Ivy.Fifo.table program k) (source a b c ds k) (Stock.pin x k)) ∧
      (∀t,alarm.fires (run x t) ↔ hit a b c ds t) ∧ (∀t,heard x t ↔ alarm.fires (run x t)) := by
  obtain ⟨e,g⟩ := station ds
  exact ⟨e,fun a b c =>
    ⟨g a b c,(g a b c).init h,simulation.correct ((g a b c).init h),
      fun k => ⟨(g a b c).pin h k,(g a b c).issued h k⟩,(g a b c).spatial h,(g a b c).column⟩⟩

end Rule30.TagRelay.Head.Stream
