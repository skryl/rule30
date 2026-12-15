import Rule30.WatchHeadCanalHarvestClock

/-! One placement depends only on the appendant length parameter.
It delays both reports to within 244 ticks after their actual
generated marks. The program and input switches do not set it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest

def age (b : Bool) := if b then 55 else 39
def span (m : Nat) := 2^(3*count m)
def elapsed (m : Nat) (b : Bool) := 7*span m-age b
def trigger (m : Nat) (b : Bool) := 8*elapsed m b
def distance (m : Nat) := (56*span m-1912350)/129+1
def delay (m : Nat) (b : Bool) := Wire.stamp (distance m) b-trigger m b

variable (n m : Nat) (b : Bool)

theorem scale : 16777216≤span m :=
  Nat.pow_le_pow_right (by decide : 0<2) (by show 24≤3*count m;unfold count;omega)

theorem startAge : (Wire.sender n true true b).E=age b := by
  rw [Wire.age]
  cases b <;> decide

theorem atEnd :
    let q := Wire.sender n true true b
    q.E+elapsed m b=Queue.launch (3*count m) [true] := by
  have h := scale m
  intro q; unfold q
  rw [startAge,elapsed,formula]
  change age b+(7*span m-age b)=span m*7
  cases b <;> simp [age] <;> omega

theorem timed :
    let q := Wire.sender n true true b
    let k := count m
    let t := elapsed m b
    Age.Run (prog m true) q 0 k t ∧
    q.State (current m true true b k) t ∧ q.Mark 5 3 (q.row t) ∧
    q.RawReport [1,0,5*m+5,0,0] 3 k 0 ∧
    (∀ j<k, ¬q.RawReport [1,0,5*m+5,0,0] 3 j 0) ∧
    ¬q.Mark 5 3 (Fork.viewed q (3*k+1) (trigger m b) 0) := by
  intro q k t
  obtain ⟨j,h,r⟩ := launch n m b k (by exact Nat.le_refl _)
  have a := h.launch (j:=0) (w:=[true,b]) (by rw [Nat.add_zero];rfl)
  rw [Nat.zero_add,Latch.Scan.start,←source,←current,show k=count m from rfl,(event m b).1] at a
  have e : j=t := Nat.add_left_cancel (a.trans (atEnd n m b).symm)
  subst j
  have g := (event m b).2.1
  exact ⟨h,r,(q.mark (p:=goal m true) r).mp g,(seen n m true true b _).mpr g,
    fun i l z => (prior m b i l).2 ((seen n m true true b i).mp z),
    Fork.noMark (atEnd n m b) (Fork.contrast (r:=3*k+1) (t:=trigger m b) (d:=0) (m:=t) rfl) _ _⟩

theorem bounds :
    0<delay m b ∧ delay m b≤244 ∧
    trigger m b+delay m b=Wire.stamp (distance m) b := by
  have h := scale m
  cases b <;> simp [delay,trigger,elapsed,age,distance,Wire.stamp] <;> omega

theorem separate :
    trigger m true+128=trigger m false ∧
    Wire.stamp (distance m) true+13=Wire.stamp (distance m) false ∧
    delay m false+115=delay m true := by
  have f := bounds m false
  have g := bounds m true
  have h := scale m
  have t : trigger m true+128=trigger m false := by simp [trigger,elapsed,age];omega
  have q : Wire.stamp (distance m) true+13=Wire.stamp (distance m) false := by simp [Wire.stamp];omega
  exact ⟨t,q,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
