import Rule30.WatchHeadCanalLaneTravel

/-! A single cell on the 36-site carrier can send a difference west.
The unedited carrier has a permanent diagonal of zeros immediately
to its west. The altered twelve-cell front enters a six-cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Packet

def D (m : Nat) := T m-11
def input (a : Int) (m : Nat) := a+2*↑(T m)
def miss (x : Row) (a : Int) (m : Nat) := trial x (input a m) false

theorem enough (m : Nat) : 63810≤T m ∧ D m+11=T m ∧ T m%18=0 ∧ D m%18=7 := by
  unfold D T P span
  omega

variable {x : Row} {a : Int} {m : Nat}

theorem earlier (t : Nat) (i : Int) (e : i+↑t<input a m) :
    run (miss x a m) t i=run x t i := by
  apply light_cone
  intro j _ l
  rw [miss,trial,if_neg (by omega)]

def edge (t : Nat) := if t%3=2 then 0 else 1
def front : Nat → Nat
  | 0 => 0x7a2
  | t+1 => evolve (Plan.Packed.join 1 2 (edge t) (front t)) 1%2^12

private theorem gate : ∀ t : Fin 3, ∀ i : Fin 2,
    (edge t.val).testBit i.val=(band t.val).testBit (34+i.val) := by decide +kernel

theorem passage (h : High x a 0 seed) (t : Nat) (l : t<D m) :
    Has (run (miss x a m) t) (input a m-↑t-2) 2 (edge t) := by
  intro i p
  have k := enough m
  have b := gate ⟨t%3,by omega⟩ ⟨i,p⟩
  dsimp only at b
  have r : edge (t%3)=edge t := by simp [edge]
  have s : band (t%3)=band t := by simp [band]
  rw [r,s] at b
  rw [earlier _ _ (by omega),input,
    show a+2*↑(T m)-↑t-2+↑i=a+↑t+↑(2*T m-2*t-2+i:Nat) by omega,
    h.run,body,if_neg (by omega),rail,show (2*T m-2*t-2+i+2*t)%36=34+i by omega]
  exact b

theorem travel (h : High x a 0 seed) (t : Nat) (l : t≤D m) :
    Has (run (miss x a m) t) (input a m-↑t) 12 (front t) := by
  induction t with
  | zero =>
    intro i p
    have k := enough m
    rw [run,Int.natCast_zero,Int.sub_zero,miss,trial,front]
    by_cases b : i=0
    · rw [b,Int.natCast_zero,Int.add_zero,if_pos rfl];decide
    rw [if_neg (by omega),input,show a+2*↑(T m)+↑i=a+↑(2*T m+i:Nat) by omega,h,body,
      if_neg (by omega),rail,show (2*T m+i+2*0)%36=i by omega]
    exact (by decide +kernel : ∀ i : Fin 12, i.val≠0 →
      (0x7a2:Nat).testBit i.val=(band 0).testBit i.val) ⟨i,p⟩ b
  | succ t ih =>
    have r := passage (m:=m) h t (by omega)
    have q := ih (by omega)
    rw [show input a m-↑t=input a m-↑t-2+↑(2:Nat) by omega] at q
    have f := (r.append q).after (m:=12) 1 (by decide)
    rw [←run_add,show input a m-↑t-2+↑(1:Nat)=input a m-↑(t+1:Nat) by omega] at f
    intro i p
    rw [front,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]
    exact f i p

private theorem cycle (k : Nat) : front (19+6*k)=0x707 := by
  have v (t : Nat) : front (19+t+6)=front (19+t) := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      rw [show 19+(t+1)+6=19+t+6+1 by omega,show 19+(t+1)=19+t+1 by omega,front,front.eq_2 (19+t),ih,
        show edge (19+t+6)=edge (19+t) by unfold edge;rw [show (19+t+6)%3=(19+t)%3 by omega]]
  induction k with
  | zero => decide +kernel
  | succ k ih => rw [show 19+6*(k+1)=19+6*k+6 by omega,v,ih]

theorem arrived (m : Nat) : front (D m)=0x707 := by
  have b := enough m
  rw [show D m=19+6*((D m-19)/6) by omega]
  exact cycle _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
