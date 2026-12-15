import Rule30.CompassQueueFlareKeyOutput

/-! The thirteen backward profiles impose a speed limit on use of
the key. In three times the position, each tick advances 26 units up
to a bounded correction. No key can arrive arbitrarily late on a
given finite installation, even with a periodic right exterior. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center (word_bit)

def correction (j : Index) : Int :=
  if j.val<4 then 0 else if j.val<6 then 21 else if j.val<7 then -11 else
  if j.val<10 then 13 else -7

private theorem allowed : ∀ j k : Index,
    2≤k.val → phase k%143=(phase j-39-↑(distance j))%143 →
    3*↑(distance j)=26+correction j-correction k := by decide +kernel

variable {x : Row} {a r : Int} {n t : Nat} {j : Index} {b : Bool}

theorem displacement (h : Profile (run x t) a j) :
    ∃ c k,Profile x c k ∧ 3*a=3*c+26*↑t+correction j-correction k := by
  induction t generalizing a j with
  | zero => exact ⟨a,j,h,by omega⟩
  | succ t ih =>
    obtain ⟨k,s,v,f⟩ := previous h
    have q := allowed j k s f
    obtain ⟨c,u,w,l⟩ := ih v
    exact ⟨c,u,w,by omega⟩

theorem speed (z : begins x) (h : Open (run x t) n b) :
    26*↑t≤3*address n+15 := by
  obtain ⟨a,j,p,e⟩ := displacement h
  have g := bound z (boundary p)
  have s : correction j≤21 := by unfold correction;repeat' first | split | omega
  rw [show correction (index b)=0 by cases b <;> rfl] at e
  omega

theorem moving (z : begins x) (h : Open (run x t) n b)
    {i : Int} (g : tap n=i+↑t) : 23*↑t+36≤3*i := by
  have a := speed z h
  unfold tap at g
  omega

private theorem periodic {d : Nat} (g : ∀ i≥r,x (i+↑d)=x i) (u : Nat)
    (i : Int) (l : r+↑u≤i) : run x u (i+↑d)=run x u i := by
  induction u generalizing i with
  | zero => exact g i (by omega)
  | succ u ih =>
    rw [run,Rule30.step,Rule30.step,show i+↑d-1=i-1+↑d by omega,
      show i+↑d+1=i+1+↑d by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem horizon (z : begins x) (h : Open (run x t) n b)
    {d : Nat} (p : 0<d) (g : ∀ i≥r,x (i+↑d)=x i) :
    23*↑t<3*r+429*↑d+15 := by
  have u (m : Nat) (i : Int) (l : r+↑t≤i) :
      run x t (i+↑m*↑d)=run x t i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,
        periodic g t _ (by have := Int.mul_nonneg (by omega : (0:Int)≤↑m) (by omega : (0:Int)≤↑d);omega),ih]
  have v := speed z h
  by_cases l : r+↑t≤address n-143*↑d
  · have s := u 143 (address n-143*↑d) l
    rw [show address n-143*↑d+↑(143:Nat)*↑d=address n by omega,
      base h (address n-143*↑d) (by omega),same (i:=37+(address n-143*↑d-address n)) (j:=37) (by omega)] at s
    have e := (departure (index b)).1
    rw [←h.2,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,s,
      show phase (index b)=37 by cases b <;> rfl] at e
    contradiction
  omega

theorem blank (z : begins x) (h : Open (run x t) n b)
    (g : ∀ i≥r,x i=false) : 23*↑t+12<3*r := by
  have f (u : Nat) (i : Int) (e : r+↑u≤i) : run x u i=false := by
    induction u generalizing i with
    | zero => exact g _ (by omega)
    | succ u ih =>
      rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  have e : (label (index b)).testBit 9=true := by cases b <;> decide
  rw [←h.2,word_bit _ _ (by decide)] at e
  have v := speed z h
  by_cases l : r+↑t≤address n+↑(9:Nat)
  · rw [f _ _ l] at e
    contradiction
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
