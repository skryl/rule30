import Rule30.DoubleLiveCycleRelayRead

/-!
The continuing computation can start from just one 1. Its launch
is a finite literal moving word. From any current phase, wait
until that word first occurs. This removes all phase preparation
from the positive input and all use of an external clock.
-/
namespace Rule30.Two.LiveCycle.Relay
open Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame add same front)
open HeadContact (single)

def depth (n : Nat) := single.distance (level n)
def origin (n : Nat) := (1:Int)+↑(depth n)

theorem below (n : Nat) : tap n= -↑(depth n) := by
  change (0:Int)-↑(depth n)=_
  omega

def Hot (n : Nat) (x : Row) :=
  ∃ u : Nat, ∀ i≥tap n, x i=frame single.seed u i

def signal (n : Nat) (x : Row) : Bool :=
  x (tap n) && decide (∀ i : Fin (depth n),
    x (tap n+1+↑i.val)=frame single.seed (first n) (tap n+1+↑i.val))

def waitFor (n : Nat) (x : Row) :=
  Odometer.first (fun t => signal n (frame x t)) (2*period n-1)

variable {n s : Nat} {x : Row}

theorem Hot.after (h : Hot n x) (t : Nat) : Hot n (frame x t) := by
  obtain ⟨u,a⟩ := h
  exact ⟨u+t,by rw [add];exact same a _⟩

private theorem top (t : Nat) (k : Int) (l : 0<k) :
    frame single.seed t k=single.seed k := by
  have g := single.reset t k (by change 0≤k;omega)
  rw [HeadContact.Train.phase,show single.period=1 by rfl,Nat.one_mul] at g
  exact g

theorem Hot.signal_iff (h : Hot n x) :
    signal n x=true ↔ Arm n true (first n) x := by
  rw [signal,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,g⟩
    refine ⟨Nat.le_refl _,(bounds n).2.1,a,?_⟩
    intro k l
    by_cases u : 0<k
    · obtain ⟨t,b⟩ := h
      rw [b _ (by omega),top t k u,top _ _ u]
    have e := below n
    have v := g ⟨(k-tap n-1).toNat,by omega⟩
    dsimp only at v
    rw [show tap n+1+↑(k-tap n-1).toNat=k by omega] at v
    exact v
  intro a
  exact ⟨a.dir,fun i => a.high _ (by omega)⟩

theorem ready (n : Nat) :
    Arm n true (first n) (frame single.seed (period n+first n)) := by
  have c : single.Armed (level n) single.seed := fun _ _ => rfl
  have d : Rightmost (frame single.seed (period n)) single.seed (tap n) :=
    ⟨by rw [show frame single.seed (period n) (tap n)=(!single.seed (tap n)) from c.toggle]
        cases single.seed (tap n) <;> decide,c.back⟩
  rw [add]
  have g := front d (first n)
  refine ⟨Nat.le_refl _,(bounds n).2.1,?_,g.2⟩
  have e : tap n<single.site-2*↑(first n) :=
    (Stop.gate _ _ (show Stop.Valid (layout n) 0 (.move 0 true (first n)) from
      ⟨Nat.le_refl _,(bounds n).2.1,fun v => by contradiction⟩)).1.order
  have z : frame single.seed (first n) (tap n)=false :=
    (single.start.after _).2 _ (by omega)
  have a := g.1
  rw [z] at a
  cases t : frame (frame single.seed (period n)) (first n) (tap n) <;>
    simp_all only [t,ne_eq,not_true_eq_false]

theorem Hot.appears (h : Hot n x) :
    ∃ t, t<2*period n ∧ signal n (frame x t)=true := by
  obtain ⟨u,a⟩ := h
  let m := 2*period n
  let v := period n+first n
  have b := bounds n
  have p : 0<m := by unfold m;omega
  obtain ⟨k,t,l,e⟩ : ∃ k t, t<m ∧ u+t=v+m*k := by
    have z := Nat.mod_add_div u m
    have f := Nat.mod_lt u p
    by_cases c : u%m≤v
    · exact ⟨u/m,v-u%m,by unfold v m at *;omega,by omega⟩
    refine ⟨u/m+1,v+m-u%m,by omega,?_⟩
    rw [Nat.mul_succ]
    omega
  refine ⟨t,l,((Hot.after ⟨u,a⟩ t).signal_iff).mpr ?_⟩
  have g := (ready n).repeat k
  rw [←add,show period n+first n+period n*(2*k)=u+t by
    rw [e,show m*k=period n*(2*k) by unfold m;rw [Nat.mul_comm 2, Nat.mul_assoc]]
    ] at g
  rw [add] at g
  exact ⟨g.lo,g.hi,(same a _ _ (Int.le_refl _)).trans g.dir,
    fun i u => (same a _ i (by omega)).trans (g.high i u)⟩

theorem Hot.acquire (h : Hot n x) :
    waitFor n x<2*period n ∧ Arm n true (first n) (frame x (waitFor n x)) ∧
      ∀ t<waitFor n x, signal n (frame x t)=false := by
  let f (t : Nat) := signal n (frame x t)
  let m := 2*period n-1
  let k := waitFor n x
  obtain ⟨a,b,e⟩ := Odometer.first_spec f m
  change k≤m at a
  have low : ∀ t<k, f t=false := fun t l => b t l
  obtain ⟨t,l,g⟩ := h.appears
  have p : f k=true := by
    cases z : f k
    · have c : k=m := e z
      by_cases w : t<k
      · have y : f t=true := g
        rw [low t w] at y
        contradiction
      rw [show k=t by unfold m at *;omega] at z
      exact z.symm.trans g
    rfl
  exact ⟨by change k<_;unfold m at *;omega,((h.after _).signal_iff).mp p,low⟩

end Rule30.Two.LiveCycle.Relay
