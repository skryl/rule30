import Rule30.DoubleTapeProbeTwinSpace
import Rule30.DoubleTapeProbeQuiet
import Rule30.TwoFiveJoint

/-! Choose one visit without knowing whether the eastern input
will be zero there. A common left program listens to the live
high write. Every other visit still transfers the register. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler Two.Feedback
open Five.Joint (accept accepted)
set_option Elab.async false

variable {x y : Row} {a n m i : Nat}

theorem Register.bank (h : Register x a n) : Bank.Ready x false 1 false (48*n) := by
  have g : ∀ u v w, ∀ j : Fin 8,
      (Seven.bits u v w).testBit (j.val+7)=(code false 1 false).testBit j.val :=
    by decide +kernel
  refine ⟨h.1,?_⟩
  intro j hj
  rw [show (-10:Int)+↑j= -17+↑(j+7:Nat) by omega,h.2 _ (by omega)]
  exact g _ _ _ ⟨j,hj⟩

theorem Register.safe (h : Register x a n) (r : Register y a m) (le : i≤n) (v : i≤m)
    (f : ∀ j<11, x j=y j) (j : Int) (lt : j< -17) :
    frame x (ticks i+21) j=frame y (ticks i+21) j := by
  have c := h.bank.safe r.bank (m:=48*i) (by omega) (by omega) f
  rw [show ticks i+21=duration (48*i)+17+4 by unfold ticks duration;omega,
    Ruler.add,Ruler.add y]
  apply light_cone
  intro k _ up
  exact c k (by omega)

namespace Observe

def tick (i : Nat) := ticks i+21
def date (i : Nat) := Five.Receiver.date (tick i) accept
def shift (i : Nat) := Five.FromRay.distance (-17) (tick i) accept
def flag (a i n : Nat) := bit1 (a+i) ^^ (!bit0 (a+i) && decide (i<n))
def base (a i : Nat) :=
  Five.FromRay.load (Seven.make (6*a) (48*i) (fun _ => false)) (-17) (tick i) accept
def source (a i n : Nat) : Row := fun j =>
  if j<11 then base a i j else init false 0 false (48*n) j
def board (x : Row) (i : Nat) := Five.FromRay.board x (-17) (tick i) accept
def front (x : Row) (i t : Nat) : Row := fun j => run (board x i) t (j+t+shift i)

structure Loaded (x : Row) (a i n : Nat) : Prop where
  reg : Register x a n
  same : ∀ j<11, x j=base a i j

theorem base.ready (a i : Nat) : Register (base a i) a i :=
  (Seven.make.ready (6*a) (48*i) (fun _ => false)).same
    (fun _ lo => Five.FromRay.high _ _ _ _ _ lo)

theorem source.loaded (a i n : Nat) : Loaded (source a i n) a i n := by
  have v := base.ready a i
  have e : high (source a i n)=high (init false 0 false (48*n)) := by
    funext j
    rw [high,high]
    split
    · rfl
    rw [source,if_neg (by omega)]
  refine ⟨⟨⟨?_,e.symm ▸ (init.ready false 0 false (48*n)).1.2⟩,?_⟩,fun _ lo => if_pos lo⟩
  · intro j hj
    exact (if_pos (by omega)).trans (v.1.1 j hj)
  intro j hj
  exact (if_pos (by omega)).trans (v.2 j hj)

theorem Loaded.shorten (h : Loaded x a i n) (lt : m<n) :
    Loaded (flip x (east m)) a i m := by
  refine ⟨h.reg.shorten lt,?_⟩
  intro j hi
  rw [flip,if_neg (by unfold east;omega),h.same j hi]

theorem Loaded.good (h : Loaded x a i n) (le : i≤n) :
    Five.FromRay.Good x (-17) (tick i) accept :=
  (Five.FromRay.default_good (Seven.make (6*a) (48*i) (fun _ => false))
    (-17) (tick i) accept).other (h.reg.safe (base.ready ..) le (Nat.le_refl _) h.same)

theorem value (h : Register x a n) (le : i≤n) :
    frame x (tick i) (-17)=flag a i n := by
  have v := h.advance le
  have t := v.output
  rw [tick,Ruler.add,t.top,t.pulse,t.sample,v.bits.2.1,v.bits.2.2,flag]
  by_cases e : i=n
  · simp [e]
  rw [decide_eq_false (by omega),decide_eq_true (by omega)]
  rfl

theorem physical (x : Row) (i t : Nat) : front x i t=frame x t :=
  funext (Five.FromRay.physical _ _ _ _ _)

theorem Loaded.alarm (h : Loaded x a i n) (le : i≤n) (t : Nat) :
    Five.detector.fires (run (board x i) t) ↔ t=date i ∧ flag a i n=true := by
  rw [board,(h.good le).pulse,accepted,value h.reg le]
  rfl

theorem Loaded.shared (h : Loaded x a i n) (le : i≤n) :
    let out := front x i (tick i) (-17)
    out=flag a i n ∧
    (∀ t, Five.detector.fires (run (board x i) t) ↔ t=date i ∧ out=true) ∧
    (i<n → front x i (ticks i+1551360) (-17)=out ∧
      front x i (ticks i+3102720) (-17)= !out) := by
  dsimp only
  rw [physical]
  refine ⟨value h.reg le,?_,?_⟩
  · rw [value h.reg le]
    exact h.alarm le
  intro lt
  have v := h.reg.advance le
  rw [show n-i=n-(i+1)+1 by omega] at v
  rw [physical,physical,tick,Ruler.add,Ruler.add x _ 3102720,Ruler.add x _ 21]
  exact ⟨v.kept.first.2,v.kept.high⟩

theorem flag.table (a i n : Nat) :
    flag a i n=[decide (i<n),false,!decide (i<n),true][(a+i)%4]! := by
  have table : ∀ j : Fin 4, ∀ b : Bool,
      (bit1 j.val ^^ (!bit0 j.val && b))=[b,false,!b,true][j.val]! := by decide +kernel
  have g := table ⟨(a+i)%4,by omega⟩ (decide (i<n))
  dsimp only at g
  rw [show bit0 ((a+i)%4)=bit0 (a+i) by unfold bit0;apply decide_eq_decide.mpr;omega,
    show bit1 ((a+i)%4)=bit1 (a+i) by unfold bit1;apply decide_eq_decide.mpr;omega] at g
  exact g

theorem board.single (x : Row) (i m : Nat) (j : Int) :
    board (flip x (east m)) i j≠board x i j ↔ j=east m+shift i := by
  rw [board,board,Five.FromRay.position,Five.FromRay.position,flip.single,shift]
  omega

end Observe
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
