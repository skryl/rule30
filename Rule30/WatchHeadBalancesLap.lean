import Rule30.WatchHeadBalances

/-!
The four-bit countdown and direction still execute on all inputs.
Every two reversals their physical scan reaches the lap register Q.
No assumptions on Q or anything below it enter this statement.
-/
namespace Rule30.HeadBalances
open HeadContact
open Ruler (frame)

def driver := HeadSplit.bare 4 15

private theorem basic : Wire driver.seed 0x7e0000 := by
  intro i
  by_cases p : i<23
  · have t : ∀ j : Fin 23, (0x7e0000:Nat).testBit j.val =
        HeadSplit.header 4 15 (-17+j.val) := by decide +kernel
    exact t ⟨i,p⟩
  have a : 0x7e0000 < 2^i := Nat.lt_of_lt_of_le (by decide : 0x7e0000<2^23)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow a]
  exact (HeadSplit.above 4 15 _ (by omega)).symm

private theorem changed : Wire (driver.phase (2^5)) 0x7e001b :=
  Port.step (v:=⟨false,false,false,false,false⟩) basic

theorem lap_ray : driver.ray 5= -13 := by
  have m : Rightmost (driver.phase (2^5)) driver.seed (-13) := by
    constructor
    · exact (show (0x7e001b:Nat).testBit 4 ≠ (0x7e0000:Nat).testBit 4 by decide) ∘
        (fun h => (changed 4).trans (h.trans (basic 4).symm))
    intro i hi
    have eq : ∀ j : Fin 23, 4<j.val →
        (0x7e001b:Nat).testBit j.val=(0x7e0000:Nat).testBit j.val := by decide +kernel
    by_cases p : i<6
    · have u := eq ⟨(i+17).toNat,by omega⟩ (by change 4<(i+17).toNat;omega)
      dsimp only at u
      rwa [changed,basic,show -17+↑(i+17).toNat=i by omega] at u
    exact driver.reset _ i (by change 0≤i;omega)
  have a := driver.armed 5 1
  have h := driver.value 5 1
  rw [Nat.mul_one] at a h
  have d : Rightmost (driver.phase (2^5)) driver.seed (driver.ray 5) := by
    have q : driver.ray 5 < driver.site := by
      have p := (driver.bounds 5).1
      unfold Train.ray
      omega
    exact ⟨by rw [h,driver.start.2 _ q];decide,a⟩
  exact d.unique m

private theorem lag (e : Train) (s : e.site=0) (a : e.ray 5= -13) :
    e.duration 5=7 := by
  rw [Train.ray,s] at a
  unfold Train.duration
  omega

variable {x : Row} {v : Bits}

theorem Port.armed (h : Port x v) : driver.Armed 5 x := by
  intro i hi
  rw [lap_ray] at hi
  exact h.header hi

theorem Port.lap (h : Port x v) :
    Reaches x driver.site (driver.distance 5) ∧
    probe x driver.site (driver.distance 5) = v.q ∧
    frame x 7 (-13) = (!v.q) ∧
    probe (frame x 512) driver.site (driver.distance 5) = frame x 7 (-13) := by
  have a := h.armed.read
  have b := h.armed.cross
  rw [lap_ray,h.read.1] at a
  rw [lag driver rfl lap_ray,lap_ray,h.read.1] at b
  have g := h.step.armed.read
  rw [lap_ray,h.step.read.1] at g
  exact ⟨h.armed.reaches,a,b,g.trans b.symm⟩

def transfer (x : Row) :=
  HeadSplit.distribute 15 (HeadSplit.readLow driver 4 x) (HeadSplit.readDirection driver 4 x)

theorem Port.upper (h : Port x v) (m : Nat) :
    ∀ i>driver.ray 5, frame x (16*m) i = driver.install (31+m) i := by
  intro i hi
  have t := driver.armed 5 1
  have p : ∀ j≥driver.ray 5+1, x j=driver.install 31 j :=
    fun j hj => (h.armed j (by omega)).trans (t j (by omega)).symm
  have a := Ruler.same p (driver.period*m) i (by omega)
  rw [driver.forever] at a
  exact a

theorem Port.balances (h : Port x v) (m : Nat) :
    transfer (frame x (16*m)) = HeadSplit.state 4 15 (31+m) := by
  have u := HeadSplit.compatible driver (k:=4)
    (fun i hi => h.upper m i (Int.lt_of_lt_of_le (HeadSplit.order driver 4) hi))
  have a := HeadSplit.reading driver 4 (31+m)
  rw [transfer,u.1,u.2,a.1,a.2]
  rfl

theorem Port.when (h : Port x v) (m : Nat) :
    Reaches (frame x (16*m)) driver.site (driver.distance 5) ↔ 32 ∣ m := by
  have t : driver.ray 5<driver.site := by rw [lap_ray];exact (by decide : (-13:Int)<0)
  have p : frame x (16*m) driver.site=true := (h.upper _ _ t).trans (driver.pulse _)
  have q : Clear (frame x (16*m)) driver.site (driver.distance 5) ↔
      Clear (driver.phase (31+m+1)) driver.site (driver.distance 5) := by
    constructor
    · intro a j l r
      exact (h.upper m j l).symm.trans (a j l r)
    intro a j l r
    exact (h.upper m j l).trans (a j l r)
  rw [reaches_iff p,q,←reaches_iff (driver.pulse _),driver.scheduled]
  change 32∣31+m+1 ↔ 32∣m
  omega

end Rule30.HeadBalances
