import Rule30.WatchHeadCanalTideResult
import Rule30.Commands

/-! A transmitter assembled on an intact synchronizing carrier.
Its inverse is completely independent of the receiving station.
The third temporal phase makes every fourth sample cold. -/
namespace Rule30.Cable
open Carrier (ray background Agree)
open Quick.Seven.Library.Steer.Back (repair restore)

def cold := ray background 3
def emit (x : Row) (u : Nat) := repair x u (-↑u) (run cold u)
def joins (x : Row) (u : Nat) := Agree 0 (ray x u) (ray cold u)
def port (u : Nat) : Int := 1-↑u
def cut (u t : Nat) : Int := -↑(28*(u-t):Nat)-↑t

theorem zero (t : Nat) : ray cold t 0=false := by
  rw [cold,←Carrier.add,Carrier.zero]

theorem quiet : cold 1=false := by decide +kernel

theorem cycle : ray cold 4=cold := by
  rw [cold,←Carrier.add,Nat.add_comm,Carrier.add,Carrier.cycle]

theorem normal {t : Nat} (l : 4∣t) : ray cold t=cold := by
  obtain ⟨n,rfl⟩ := l
  induction n with
  | zero => funext i;simp [ray,run]
  | succ n h => rw [Nat.mul_succ,Carrier.add,h,cycle]

variable {x : Row} {u t : Nat}

theorem joined (x : Row) (h : 0<u) :
    joins (emit x u) u ∧
    ∀t≤u,∀i : Int,i> -↑u-↑u+↑t → run (emit x u) t i=run x t i := by
  let y : Row := fun i => if i≤ -↑u then run cold u i else run x u i
  have f : ∀i> -↑u,y i=run x u i := fun i l => if_neg (by omega)
  have g : ∀i≤ -↑u,run cold u i=y i := fun i l => (if_pos l).symm
  have e : emit x u=repair x u (-↑u) y := by
    unfold emit
    cases u with
    | zero => omega
    | succ u => rw [repair,repair,Rotor.Front.Pair.Compass.Queue.Flare.Key.identical g]
  rw [e]
  refine ⟨?_,(restore f).2⟩
  intro i hi
  rw [ray,ray,(restore f).1]
  exact if_pos (by omega)

theorem direct (x : Row) (h : 0<u) :
    ray (emit x u) u 1=run x u (port u) :=
  (joined x h).2 u (by omega) _ (by omega)

theorem upper (x : Row) (h : 0<u) (i : Int) (e : 1-2*↑u≤i) :
    emit x u i=x i := (joined x h).2 0 (by omega) _ (by omega)

theorem tail (h : joins x u) (t : Nat) (e : t≤u) :
    Commands.Tail (ray x t) (u-t) (3+t) := by
  suffices ∀k t : Nat,t+k=u → Commands.Tail (ray x t) k (3+t) from
    this (u-t) t (Nat.add_sub_of_le e)
  intro k
  induction k with
  | zero =>
    intro t l
    rw [Nat.add_zero] at l
    subst t
    intro i _
    rw [Commands.edge,Carrier.add]
    exact h _ (by omega)
  | succ k ih =>
    intro t l
    have b := ih (t+1) (by omega)
    rw [Carrier.add,←Nat.add_assoc] at b
    exact Commands.restore b

theorem intact (h : joins x u) (t : Nat) (e : t≤u) (i : Int) (a : i≤cut u t) :
    run x t i=run cold t i := by
  unfold cut at a
  let k := (-i-↑t).toNat
  have b := tail h t e k (by unfold k;omega)
  rw [Commands.edge,Carrier.add,←cold,ray,ray,
    show -↑k-↑t=i by unfold k;omega] at b
  exact b

theorem before (h : joins x u) (i : Int) (a : i≤ -↑(28*u:Nat)) : x i=cold i :=
  intact h 0 (Nat.zero_le _) i (by simpa [cut])

theorem after (h : joins x u) (t : Nat) (e : u≤t) : Agree 0 (ray x t) (ray cold t) := by
  rw [show t=u+(t-u) by omega,Carrier.add,Carrier.add]
  exact Carrier.Agree.after h _

theorem crossing (h : joins x u) (t : Nat) :
    (ray x (u+t) 1 ^^ ray cold (u+t) 1)=(ray x u 1 ^^ ray cold u 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,Carrier.advance,Carrier.advance,
      after h (u+t) (by omega) _ (show (1:Int)-2≤0 by decide),
      show (1:Int)-1=0 by decide,after h (u+t) (by omega) 0 (by omega),zero]
    simpa [localRule,Bool.xor_assoc,Bool.xor_left_comm] using ih

theorem deliver (h : joins x u) (p : 4∣u) (q : 4∣t) (e : u≤t) :
    run x t (port t)=run x u (port u) := by
  have g := crossing h (t-u)
  rw [Nat.add_sub_of_le e,normal p,normal q,quiet,Bool.xor_false,Bool.xor_false] at g
  exact g

end Rule30.Cable
