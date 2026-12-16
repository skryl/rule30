import Rule30.PentaEqualClock

/-! At every tick the boundary ray in the installed receiver
inverts after 1024 ticks and repeats after 2048. This also gives
the exact eventual period, not just an upper bound. -/
namespace Rule30.Penta.Equal.Retry
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 400000
variable {x y w b : Bool}

def carrier (x y : Bool) (t : Nat) := run (row x y) t (5309148+↑t)

private theorem head (x y : Bool) (i : Int) (l : 5309148≤i) :
    run (row x y) 1024 (i+1024)=if i=5309148 then !row x y i else row x y i := by
  have p : -27≤i-shift := by rw [geometry.2.1];omega
  have a := retained x y 1024 (i-shift+1024) (by omega)
  have b := retained x y 0 (i-shift) (by omega)
  rw [show i-shift+1024+shift=i+1024 by omega] at a
  rw [run,run,Int.sub_add_cancel] at b
  rw [a,b,raw]
  have at7 : q.tap 7= -27 := taps 2
  have g : q.after (q.stream (phase x y)) (2^7*1) (i-shift)=
      if i=5309148 then !(q.stream (phase x y) (i-shift)) else q.stream (phase x y) (i-shift) := by
    rw [q.clock]
    split
    · rw [show i-shift=q.tap 7 by rw [geometry.2.1,at7];omega,
        q.stride,decide_eq_true (by decide : 1%2=1),Bool.xor_true]
    exact q.periodic _ _ _ _ (by rw [geometry.2.1,at7];omega)
  exact g

theorem halfTurn (x y : Bool) (t : Nat) (i : Int) (l : 5309148+↑t≤i) :
    run (row x y) (t+1024) (i+1024)=
      if i=5309148+↑t then !run (row x y) t i else run (row x y) t i := by
  induction t generalizing i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero]
    exact head x y i (by omega)
  | succ t ih =>
    rw [show t+1+1024=t+1024+1 by omega]
    change Rule30.step (run (row x y) (t+1024)) (i+1024)=
      if i=5309148+↑(t+1:Nat) then !Rule30.step (run (row x y) t) i else
        Rule30.step (run (row x y) t) i
    rw [Rule30.step,Rule30.step,
      show i+1024-1=i-1+1024 by omega,show i+1024+1=i+1+1024 by omega,
      ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    by_cases z : i=5309148+↑(t+1:Nat)
    · rw [if_pos z,if_pos (by omega),if_neg (by omega),if_neg (by omega)]
      simp [localRule]
    rw [if_neg z,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem antiperiod (x y : Bool) (t : Nat) :
    carrier x y (t+1024)=(!carrier x y t) := by
  rw [carrier,carrier,show (5309148:Int)+↑(t+1024:Nat)=5309148+↑t+1024 by omega,
      halfTurn _ _ _ _ (by omega),if_pos rfl]

theorem cycle (x y : Bool) (t n : Nat) :
    carrier x y (t+2048*n)=carrier x y t := by
  rw [carrier,carrier,show (5309148:Int)+↑(t+2048*n:Nat)=5309148+↑t+↑(2048*n:Nat) by omega,
      periodic _ _ _ _ _ (by omega)]

private theorem halfway (n d : Nat) (h : ¬2^(n+1) ∣ d) :
    ∃k j : Nat,d*k=2^n+2^(n+1)*j := by
  induction n with
  | zero => exact ⟨1,d/2,by rw [show 2^(0+1)=2 by decide] at h;omega⟩
  | succ n ih =>
    by_cases e : 2^(n+1) ∣ d
    · obtain ⟨v,rfl⟩ := e
      have a : v%2=1 := by
        apply Classical.byContradiction
        intro c
        apply h
        rw [Nat.pow_succ]
        exact ⟨v/2,by rw [Nat.mul_assoc,show 2*(v/2)=v by omega]⟩
      exact ⟨1,v/2,by
        rw [Nat.mul_one,Nat.pow_succ _ (n+1),Nat.mul_assoc,Nat.add_comm (2^(n+1)),
          ←Nat.mul_succ,show (2*(v/2)).succ=v by omega]⟩
    obtain ⟨k,j,g⟩ := ih e
    exact ⟨k*2,j,by
      rw [←Nat.mul_assoc,g,Nat.add_mul,←Nat.pow_succ,
        Nat.mul_assoc (2^(n+1)),Nat.mul_comm j 2,←Nat.mul_assoc,←Nat.pow_succ]⟩

theorem exactPeriod (x y : Bool) (cut d : Nat) :
    (∀t≥cut,carrier x y (t+d)=carrier x y t) ↔ 2048 ∣ d := by
  constructor
  · intro h
    have repeated (k : Nat) : carrier x y (cut+d*k)=carrier x y cut := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]
    apply Classical.byContradiction
    intro e
    obtain ⟨k,j,g⟩ := halfway 10 d e
    change d*k=1024+2048*j at g
    have r := repeated k
    rw [g,←Nat.add_assoc,cycle,antiperiod] at r
    cases z : carrier x y cut <;> simp [z] at r
  rintro ⟨n,rfl⟩ t _
  exact cycle _ _ _ _

end Rule30.Penta.Equal.Retry
