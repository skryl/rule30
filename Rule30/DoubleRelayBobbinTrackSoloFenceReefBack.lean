import Rule30.DoubleRelayBobbinTrackSoloFenceReef
import Rule30.CenterEdge

/-! A periodic western margin in any later row forces the actual
initial stock, independently of the two bits entering the inverse.
The worst individual step costs nine sites. Phase tracking reduces
the amortized cost to seven sites and three fixed sites. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
open Center.Reverse (word invert invert_ok short head)
set_option Elab.async false

private def reserve (z : Int) : Nat :=
  [4,3,8,7,6,9,8,3,6,5,4,3,7,6,3][(z%15).toNat]!

private theorem reverse {x : Row} (i z : Int)
    (s : ∀k : Nat,k<reserve z → Rule30.step x (i+1+↑k)=stock (z+1+3+↑k)) :
    x i=stock z := by
  have table : ∀j : Fin 15,∀u : Fin 4,
      invert (word stock (j.val+1+3) (reserve j.val)) u.val (reserve j.val)%2=
      (stock j.val).toNat := by decide +kernel
  let j : Fin 15 := ⟨(z%15).toNat,by omega⟩
  have a : (j.val : Int)=z%15 := by unfold j;simp;omega
  have b : reserve j.val=reserve z := by unfold reserve;rw [a,Int.emod_emod]
  have eq : word (Rule30.step x) (i+1) (reserve z)=word stock (j.val+1+3) (reserve z) :=
    Center.words_equal fun k l => (s k l).trans (cycle (by omega))
  have f := invert_ok x i (reserve z)
  rw [eq] at f
  have g := table j ⟨word x (i+↑(reserve z)) 2,short _ _ 2⟩
  dsimp only at g
  rw [b,f,head,cycle (i:=j.val) (j:=z) (by omega)] at g
  cases h : x i <;> cases u : stock z <;> simp [h,u] at g ⊢

variable {x : Row} {j : Int} {t : Nat}

theorem back (c : Int) (h : ∀i<j,run x t i=stock (i+c+3*↑t)) :
    ∀i<j-9*↑t,x i=stock (i+c) := by
  induction t generalizing j with
  | zero => simpa [run] using h
  | succ t ih =>
    have e : ∀i<j-9,run x t i=stock (i+c+3*↑t) := by
      intro i l
      apply reverse
      intro k u
      have b : ∀p : Fin 15,[4,3,8,7,6,9,8,3,6,5,4,3,7,6,3][p.val]!≤9 := by decide
      have z : reserve (i+c+3*↑t) ≤ 9 := b ⟨_,show ((i+c+3*↑t)%15).toNat<15 by omega⟩
      rw [←run,h _ (by omega)]
      exact cycle (by omega)
    exact fun i l => ih e i (by omega)

theorem coalesce (h : ∀i<j,run x t i=stock (i+3*↑t)) :
    ∀i<j-9*↑t,x i=stock i := by
  simpa only [Int.add_zero] using back (x:=x) (t:=t) (j:=j) 0 (by simpa using h)

private def strip (z : Int) : Int :=
  [7,8,9,3,4,5,6,7,3,4,5,6,7,8,6][(z%15).toNat]!

private def tax (z : Int) : Int :=
  [0,1,2,0,0,0,1,2,0,0,0,1,2,3,0][(z%15).toNat]!

private theorem small {i z : Int} (l : strip z<i) :
    reserve (z-i-3)<i := by
  have e : 0≤strip z := by
    have a : ∀p : Fin 15,0≤strip p.val := by decide
    have b := a ⟨(z%15).toNat,by omega⟩
    dsimp only at b
    rw [show ((z%15).toNat:Int)=z%15 by omega,strip,Int.emod_emod] at b
    exact b
  by_cases h : 10≤i
  · have b : ∀p : Fin 15,[4,3,8,7,6,9,8,3,6,5,4,3,7,6,3][p.val]!≤9 := by decide
    have f : reserve (z-i-3)≤9 := b ⟨_,show ((z-i-3)%15).toNat<15 by omega⟩
    omega
  have a : ∀p : Fin 15,∀q : Fin 10,strip p.val<q.val →
      reserve (p.val-q.val-3)<(q.val:Int) := by decide +kernel
  have b := a ⟨(z%15).toNat,by omega⟩ ⟨i.toNat,by omega⟩
  dsimp only at b
  rw [show ((z%15).toNat:Int)=z%15 by omega,show (i.toNat:Int)=i by omega,strip,
    Int.emod_emod,reserve,show (z%15-i-3)%15=(z-i-3)%15 by omega] at b
  exact b l

private def loss : Nat → Int → Int
  | 0,_ => 0
  | t+1,z => strip z + loss t ((z-3-strip z)%15)

private theorem bound (t : Nat) (z : Int) : loss t z≤7*↑t+tax z := by
  have claim (z : Int) : 0≤tax z ∧ strip z+tax ((z-3-strip z)%15)≤7+tax z := by
    have a : ∀p : Fin 15,0≤tax p.val ∧
      strip p.val+tax ((↑p.val-3-strip p.val)%15)≤7+tax p.val := by decide +kernel
    have b := a ⟨(z%15).toNat,by omega⟩
    dsimp only at b
    rw [show ((z%15).toNat:Int)=z%15 by omega,
      show strip (z%15)=strip z by unfold strip;rw [Int.emod_emod],
      show tax (z%15)=tax z by unfold tax;rw [Int.emod_emod],
      show (z%15-3-strip z)%15=(z-3-strip z)%15 by omega] at b
    exact b
  induction t generalizing z with
  | zero => simpa [loss] using (claim z).1
  | succ t ih =>
    have d := claim z
    have w := ih ((z-3-strip z)%15)
    rw [loss]
    omega

private theorem margin (c : Int) (h : ∀i<j,run x t i=stock (i+c+3*↑t)) :
    ∀i<j-loss t ((j+c+3*↑t)%15),x i=stock (i+c) := by
  induction t generalizing j with
  | zero => simpa [loss,run] using h
  | succ t ih =>
    let z := (j+c+3*↑(t+1:Nat))%15
    have e : ∀i<j-strip z,run x t i=stock (i+c+3*↑t) := by
      intro i l
      apply reverse
      intro k u
      have w := small (z:=z) (i:=j-i) (by omega)
      rw [show reserve (z-(j-i)-3)=reserve (i+c+3*↑t) by
        unfold reserve z;congr 2;omega] at w
      rw [←run,h _ (by omega)]
      exact cycle (by omega)
    have g := ih e
    rw [show (j-strip z+c+3*↑t)%15=(z-3-strip z)%15 by unfold z;omega] at g
    rw [loss]
    change ∀i<j-(strip z+loss t ((z-3-strip z)%15)),x i=stock (i+c)
    exact fun i l => g i (by omega)

theorem back7 (c : Int) (h : ∀i<j,run x t i=stock (i+c+3*↑t)) :
    ∀i<j-7*↑t-3,x i=stock (i+c) := by
  have f : ∀p : Fin 15,tax p.val≤3 := by decide
  have b := f ⟨((j+c+3*↑t)%15).toNat,by omega⟩
  dsimp only at b
  rw [show (((j+c+3*↑t)%15).toNat:Int)=(j+c+3*↑t)%15 by omega] at b
  have d := bound t ((j+c+3*↑t)%15)
  exact fun i l => margin c h i (by omega)

theorem coalesce7 (h : ∀i<j,run x t i=stock (i+3*↑t)) :
    ∀i<j-7*↑t-3,x i=stock i := by
  simpa only [Int.add_zero] using back7 (x:=x) (t:=t) (j:=j) 0 (by simpa using h)

private theorem triple (n : Nat) : loss (3*n) 2=21*↑n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3*n+3 by omega]
    change (9:Int)+(5+(7+loss (3*n) 2))=_
    omega

theorem backGate (c : Int) (h : ∀i<j,run x t i=stock (i+c+3*↑t))
    (e : (j+c+3*↑t)%15=2) (p : 3∣t) :
    ∀i<j-7*↑t,x i=stock (i+c) := by
  have f := margin c h
  rw [e] at f
  obtain ⟨n,rfl⟩ := p
  rw [triple] at f
  exact fun i l => f i (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
