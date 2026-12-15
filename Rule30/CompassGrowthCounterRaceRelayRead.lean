import Rule30.CompassGrowthCounterRaceRelayInlet

/-!
At the inlet the west is blank for at least twelve cells.
When the sample is negative, the two bits immediately to the
east force the next sample to be positive, for *all* right
extensions. Thus both candidate lengths have a genuine last
positive debit followed by a zero indication. -/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open Center.Reverse (word short)
open Cancel.Feedback (slide slide_word)

private def cone : Nat → Nat → Nat
  | 0,w => w
  | k+1,w => cone k (slide (2*k+1) w)

private theorem cone_eq (z : Row) (j : Int) (t : Nat) :
    word (run z t) (j+↑t) 1=cone t (word z j (2*t+1)) := by
  induction t generalizing z j with
  | zero => simp only [run,cone,Int.natCast_zero,Int.add_zero]
  | succ t ih =>
    rw [show j+↑(t+1:Nat)=j+1+↑t by omega,show run z (t+1)=run (step z) t by
      rw [Nat.add_comm,run_add];rfl,ih,slide_word,cone,show 2*(t+1)+1=2*t+1+2 by omega]

private theorem closure (v : Fin 512) : cone 11 (8192+16384*v.val)=1 := by
  decide +revert +kernel

private theorem zeros (x : Row) (i : Int) (k n : Nat)
    (h : ∀j : Nat,j<k → x (i+j)=false) :
    word x i (k+n)=2^k*word x (i+↑k) n := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have e : x i=false := by simpa using h 0 (by omega)
    have g : ∀ j : Nat,j<k → x (i+1+j)=false := by
      intro j l
      rw [show i+1+↑j=i+↑(j+1:Nat) by omega]
      exact h _ (by omega)
    rw [show k+1+n=k+n+1 by omega,word,e,ih _ g,show i+1+↑k=i+↑(k+1:Nat) by omega,
      Nat.pow_succ,Nat.mul_comm (2^k) 2,←Nat.mul_assoc]
    simp

theorem forced {x : Row} {p : Int} (l : ∀i,p-11≤i → i<p → x i=false)
    (a : x p=false) (b : x (p+1)=false) (c : x (p+2)=true) :
    run x 11 p=true := by
  have g : ∀j : Nat,j<13 → x (p-11+↑j)=false := by
    intro j h
    by_cases u : j=11
    · rw [show p-11+↑j=p by omega,a]
    by_cases v : j=12
    · rw [show p-11+↑j=p+1 by omega,b]
    exact l _ (by omega) (by omega)
  have w : word x (p-11) (2*11+1)=8192+16384*word x (p+3) 9 := by
    rw [show 2*11+1=13+10 by decide,zeros x _ _ _ g,show p-11+↑(13:Nat)=p+2 by omega,
      word,c,show p+2+1=p+3 by omega]
    simp only [Bool.toNat_true]
    omega
  have r := cone_eq x (p-11) 11
  rw [w,closure ⟨word x (p+3) 9,short ..⟩,show p-11+↑(11:Nat)=p by omega,word,word] at r
  cases e : run x 11 p <;> simp [e] at r ⊢

def amount (n : Nat) (b : Bool) := 2*n+(!b).toNat

variable {m n i : Nat} {b : Bool}

theorem neighbors (h : i≤2*n) :
    let z := run (physical m n b) (11*i)
    z (port m n+1)=false ∧ z (port m n+2)=true := by
  have a : 11*i≤tick n := by unfold tick;omega
  dsimp only
  rw [upper _ _ _ _ a _ (by unfold ray;omega),upper _ _ _ _ a _ (by unfold ray;omega)]
  exact (background m n i).2

theorem positive (h : i<amount n b) : run (physical m n b) (11*i) (port m n)=false := by
  by_cases l : i<2*n
  · have a : 11*i<tick n := by unfold tick;omega
    rw [upper _ _ _ _ (Nat.le_of_lt a) _ (by unfold ray;omega)]
    exact (background m n i).1
  cases b with
  | true => simp [amount] at h;omega
  | false =>
    simp [amount] at h
    rw [show 11*i=tick n by unfold tick;omega,raw]

theorem credit (h : i<amount n b) :
    run (physical m n b) (11*i+1) (port m n+1)=true := by
  have q := neighbors (m:=m) (b:=b) (i:=i) (n:=n)
    (by cases b <;> simp [amount] at h <;> omega)
  rw [run,step,Int.add_sub_cancel,positive h,q.1,show port m n+1+1=port m n+2 by omega,q.2]
  rfl

theorem last (a : n≤m) :
    run (physical m n b) (11*amount n b) (port m n)=true := by
  cases b with
  | true =>
    rw [show 11*amount n true=tick n by simp [amount,tick];omega,raw]
  | false =>
    have q := neighbors (m:=m) (b:=false) (i:=2*n) (n:=n) (by omega)
    dsimp only at q
    rw [show 11*(2*n)=tick n by unfold tick;omega] at q
    rw [show 11*amount n false=tick n+11 by simp [amount,tick];omega,run_add]
    apply forced _ (raw ..) q.1 q.2
    intro i u l
    rw [ready m n false _ l]
    have := (lengths a).2
    exact clear m n _ (by omega) l

theorem debit (a : n≤m) (h : i≤amount n b) :
    run (physical m n b) (11*i) (port m n)=decide (i=amount n b) := by
  by_cases e : i=amount n b
  · rw [e,last a,decide_eq_true rfl]
  rw [positive (by omega : i<amount n b),decide_eq_false e]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
