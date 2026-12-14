import Rule30.WatchHeadPipeBank

/-!
The first memory slot on ray −2 can serve as the low bit of an
unbounded register. The next addresses depend on the seed. At
4096 ticks the whole row encodes one or two increments. The two
written operands are regenerated in each group of four sweeps.
-/
namespace Rule30.HeadPipe
open Ruler (frame add)
open HeadContact (probe write Reaches Stops Train digit)

variable (y z : Bool)

def counter : Train where
  seed := seed y z
  site := 0
  period := period y z 0
  active := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  start := (train y z).start
  ready := by
    intro j hj
    have a : Armed y z 0 (seed y z) := armed_iff.mpr (fun _ _ => rfl)
    have h := armed_iff.mp a.cycle.1
    rw [entry] at h
    exact h _ (by omega)

theorem phase (n : Nat) :
    (counter y z).phase n=(train y z).phase (2^level y z 0*n) := by
  change frame (seed y z) (period y z 0*n)=frame (seed y z) (2048*(2^level y z 0*n))
  rw [period,Nat.mul_assoc]

theorem locations (i : Nat) : (counter y z).distance i=slot y z i := by
  have u := (counter y z).stop i 0
  have v := (train y z).stop (level y z i) 0
  rw [Nat.mul_one,phase,←Nat.pow_add,show level y z 0+i=level y z i by
    simp [level]] at u
  rw [Nat.mul_one] at v
  exact Stops.unique (Nat.lt_of_le_of_lt (Nat.zero_le _) ((counter y z).bounds _).1)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) ((train y z).bounds _).1) u v

def code (n : Nat) := (counter y z).install n

theorem encode (n : Nat) : code y z n=frame (seed y z) (period y z 0*(n+1)) := rfl

theorem blank (n : Nat) (j : Int)
    (out : j< -2*↑(period y z 0*(n+1):Nat) ∨ 50<j) : code y z n j=false := by
  rw [encode,frame]
  rcases out with a|b
  · exact ((counter y z).start.after _).2 _ (by rw [show (counter y z).site=0 by rfl];omega)
  have h := Cascade.ahead (seed y z) 50 (fun k g => finite _ _ (.inr g))
    (period y z 0*(n+1)) (50-j) (by omega)
  rwa [Cascade.frame,show 50+↑(period y z 0*(n+1):Nat)-(50-j)
    =j+↑(period y z 0*(n+1):Nat) by omega] at h

theorem decode (n w : Nat) : (counter y z).valueAt (code y z n) w=n%2^w :=
  (counter y z).installed n w

theorem armed (n : Nat) : Armed y z 0 (code y z n) := by
  rw [code,Train.install,phase]
  exact (train y z).armed _ _

theorem count_step (n : Nat) :
    frame (code y z n) (period y z 0)=code y z (n+1) :=
  (counter y z).increment n

/-- The gate is a physical computation at the same two addresses
in every encoded state. The counter speed is fixed by the program. -/
theorem controlled (n : Nat) :
    let x := code y z n
    let f := frame x 512
    let q := frame x 2048 (-1)
    f 3=(!y) ∧ f 1=z ∧ q=((!f 3) || f 1) ∧
    frame x 4096=code y z (n+(if q then 1 else 2)) := by
  obtain ⟨h,a⟩ := (armed y z n).machine
  refine ⟨h.supply.2.1,h.supply.2.2.2.1,(h.entry a).1,?_⟩
  rw [(h.branch a).1]
  cases p : (y || z)
  · have e : period y z 0=2048 := by rw [period,level,p];rfl
    rw [show 4096=2048+2048 by decide,add,←e,count_step,count_step]
    rfl
  have e : period y z 0=4096 := by rw [period,level,p];rfl
  rw [←e,count_step];rfl

theorem ripple (n : Nat) :
    ∃ i, Stops (code y z n) 0 (slot y z i) ∧
      (∀ j, Reaches (code y z n) 0 (slot y z j) ↔ j≤i) ∧
      (∀ j≤i, probe (code y z n) 0 (slot y z j)=(!digit n j) ∧
        write (code y z n) 0 (slot y z j)=(!digit (n+1) j)) ∧
      n%2^(i+1)=2^i-1 ∧ (n+1)%2^(i+1)=2^i ∧ n/2^(i+1)=(n+1)/2^(i+1) := by
  obtain ⟨i,a,b,c⟩ := (counter y z).ripple n
  simp only [←locations]
  refine ⟨i,a,b,?_,c⟩
  intro j p
  exact ((counter y z).visit ((b j).2 p)).2

end Rule30.HeadPipe
