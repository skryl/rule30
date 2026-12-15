import Rule30.MotorEchoZero

/-! A delayed count measurement on the physical command ray.
All larger counts present the same clock up to the selected comparison.
Equality changes exactly the later input to the command. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Ruler (frame same)
open Rotor.Front (shift)
open Rotor.Front.Pair

def target (q : Nat) := 9*q+3
def wait (q : Nat) := 10*Compass.probe q
def result (p : Program) (c n q : Nat) := decide (Compass.count p c n=target q)

theorem delay_time (q : Nat) : wait q=2020*q+670 := by
  unfold wait Compass.probe
  omega

variable (p : Program) (n c q : Nat)

private theorem high_ray (x : Row) (u : Nat) (i : Int) (hi : 0≤i) :
    frame x u (port n (wait q)+1+i)=
      frame (Compass.full false (shift x (port n (wait q)+1))) u i := by
  let r := port n (wait q)+1
  have e : ∀ j≥0, shift x r j=Compass.full false (shift x r) j :=
    fun _ hj => (if_neg (by omega)).symm
  have a := same e u i hi
  rwa [Rotor.Front.move,shift,Int.add_comm i r] at a

private theorem phase (j : Int) : Compass.stock (wait q) j=Compass.bit (92+j) := by
  rw [Compass.stock,delay_time]
  apply Compass.bit.same
  omega

theorem read_drive {m : Nat} {x : Row}
    (data : Compass.Record m (shift x (port n (wait q)+1))) (lo : target q≤m) :
    Drive x (clock n 1 (wait q)) (port n (wait q))
      (wait q) (decide (m=target q)) := by
  have pos : m≠0 := by unfold target at lo;omega
  have h := data.noKick
  rw [Compass.form,Compass.gap,if_neg pos,if_neg pos] at h
  have early := Compass.Port.Wake.Write.advance h (Compass.probe q)
  have later := (h.right (Compass.probe q)).1
  let r := port n (wait q)
  have lead : -2≤202*(m:Int)-5-9*(Compass.probe q:Int) := by
    unfold target at lo
    unfold Compass.probe
    omega
  have trace (u : Nat) (lt : u<wait q) (i : Int) (hi : 0≤i) (small : i≤1) :
      frame x u (r+1+i)=Compass.stock u i := by
    rw [high_ray n q x _ _ hi]
    simpa only [Nat.zero_add] using early u lt i (by omega)
  have clock_pair : frame (clock n 1 (wait q)) (wait q) (r+1)=false ∧
      frame (clock n 1 (wait q)) (wait q) (r+2)=true := by
    rw [show r+1=port n (wait q)+↑(1:Nat)+0 by unfold r;omega,
        show r+2=port n (wait q)+↑(1:Nat)+1 by unfold r;omega,
        clock_phase,clock_phase,phase,phase]
    decide
  have previous (u : Nat) (lt : u<wait q) (i : Int) (l : r<i) (b : i≤r+2) :
      frame x u i=frame (clock n 1 (wait q)) u i := by
    rw [show i=r+1+(i-r-1) by omega,trace _ lt _ (by omega) (by omega)]
    exact (clock_phase n 1 (wait q) u (i-r-1)).symm
  by_cases e : m=target q
  · have eq : 202*(m:Int)-5-9*(Compass.probe q:Int)= -2 := by
      rw [e];unfold target Compass.probe;omega
    rw [eq] at later
    have mark (j : Nat) (hj : j<3) :
        frame x (wait q) (r+1+↑j)=
          (17:Nat).testBit (j+2) := by
      rw [high_ray n q x _ _ (by omega),show (j:Int)= -2+↑(j+2:Nat) by omega]
      exact later.2.1.1 (j+2) (by change j+2<5;omega)
    have a := mark 0 (by decide)
    have b := mark 1 (by decide)
    have d := mark 2 (by decide)
    rw [show r+1+↑(0:Nat)=r+1 by omega] at a
    rw [show r+1+↑(1:Nat)=r+2 by omega] at b
    rw [show r+1+↑(2:Nat)=r+3 by omega] at d
    refine ⟨previous,a,?_,?_,clock_pair⟩
    · rw [decide_eq_true e]
      exact b
    · rw [d];exact Bool.or_true _
  have high : 1<202*(m:Int)-5-9*(Compass.probe q:Int) := by
    unfold target at lo e;unfold Compass.probe;omega
  have low (j : Int) (hj : 0≤j) (sm : j≤1) :
      frame x (wait q) (r+1+j)=Compass.bit (92+j) := by
    rw [high_ray n q x _ _ hj,←phase]
    simpa only [Nat.zero_add] using later.early j (by omega)
  have a := low 0 (by decide) (by decide)
  have b := low 1 (by decide) (by decide)
  rw [Int.add_zero] at a
  rw [show r+1+1=r+2 by omega] at b
  refine ⟨previous,a.trans (by decide),?_,?_,clock_pair⟩
  · rw [decide_eq_false e]
    exact b.trans (by decide)
  have val : frame x (wait q) (r+2)=true := b.trans (by decide)
  rw [val,Bool.true_or]

theorem echo_drive (lo : target q≤Compass.count p c n) :
    Drive (lastRow p n 1 (wait q) c) (clock n 1 (wait q)) (port n (wait q))
      (wait q) (result p c n q) := by
  have h := physical p n 1 (wait q) c (by decide) (Nat.le_refl _)
  rw [show stage n 1 (wait q) n=port n (wait q)+1 by
    unfold stage start port Compass.base;omega] at h
  exact read_drive n q h lo

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
