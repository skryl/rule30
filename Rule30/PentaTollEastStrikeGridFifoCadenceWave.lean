import Rule30.PentaTollEastStrikeGridFifoCadenceForbid

/-! A triangular sweep of all integer rays, with each relative
coordinate held for two dyadic blocks. The first block can carry an
arbitrary replay. The second may carry the timing word. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

def zig (m i : Nat) : Int :=
  if i≤5*m then (i:Int)-4*m else if i≤7*m then 6*(m:Int)-i else (i:Int)-8*m

def wave (i : Nat) : Int :=
  if i<4 then 0 else zig (2^(i.log2-2)) i

def base (q : Nat) := -28+wave (q/2)

theorem stretch (i : Nat) (l : 4≤i) :
    4*2^(i.log2-2)≤i ∧ i<8*2^(i.log2-2) := by
  have e : 2≤i.log2 := (Nat.le_log2 (by omega)).mpr l
  have p := Nat.log2_self_le (show i≠0 by omega)
  have b : i<2^(i.log2+1) := Nat.lt_log2_self
  rw [show i.log2+1=3+(i.log2-2) by omega,Nat.pow_add] at b
  rw [show i.log2=2+(i.log2-2) by omega,Nat.pow_add] at p
  exact ⟨p,b⟩

theorem phase (e i : Nat) (l : 4*2^e≤i) (u : i<8*2^e) : wave i=zig (2^e) i := by
  have := Nat.two_pow_pos e
  have h : i.log2=e+2 := by
    obtain ⟨k,y⟩ := Nat.exists_eq_add_of_le l
    rw [y,show 4*2^e=2^(e+2) by rw [Nat.pow_add,Nat.mul_comm]]
    apply logarithm
    rw [Nat.pow_add]
    omega
  rw [wave,if_neg (by omega),h,Nat.add_sub_cancel]

theorem zigStep (m i : Nat) : zig m i-1≤zig m (i+1) ∧ zig m (i+1)≤zig m i+1 := by
  unfold zig
  split <;> split <;> first | omega | split <;> omega

theorem waveStep (i : Nat) : wave i-1≤wave (i+1) ∧ wave (i+1)≤wave i+1 := by
  by_cases g : i<4
  · rw [wave,if_pos g]
    by_cases h : i+1<4
    · rw [wave,if_pos h];omega
    rw [show i+1=4 by omega,phase 0 4 (by decide) (by decide)]
    decide
  let e := i.log2-2
  obtain ⟨l,u⟩ : 4*2^e≤i ∧ i<8*2^e := stretch i (by omega)
  rw [phase e i l u]
  by_cases h : i+1<8*2^e
  · rw [phase e (i+1) (by omega) h]
    exact zigStep _ _
  have f : 2^(e+1)=2^e*2 := Nat.pow_succ _ _
  rw [phase (e+1) (i+1) (by omega) (by omega),f]
  unfold zig
  split <;> split <;> first | omega | split <;> omega

theorem evenBase (q : Nat) (b : q%2=1) : base q=base (q-1) := by
  rw [base,base,show (q-1)/2=q/2 by omega]

theorem change (q : Nat) : base q-1≤base (q+1) ∧ base (q+1)≤base q+1 := by
  unfold base
  by_cases l : (q+1)/2=q/2
  · rw [l];omega
  rw [show (q+1)/2=q/2+1 by omega]
  have := waveStep (q/2)
  omega

def magnitude (j : Int) (n : Nat) := ((j+28).natAbs+n+4).log2+1
def wind (j : Int) (n : Nat) :=
  let m := 2^magnitude j n
  if -28≤j then 4*m+(j+28).toNat else 6*m+(-(j+28)).toNat
def index (j : Int) (n : Nat) := 2*wind j n

theorem reach (j : Int) (n : Nat) :
    n+8≤index j n ∧ base (index j n)=j ∧ base (index j n+1)=j := by
  let e := magnitude j n
  have h : (j+28).natAbs+n+4<2^e := Nat.lt_log2_self
  have b : 4*2^e≤wind j n ∧ wind j n<8*2^e ∧ n+8≤2*wind j n := by
    dsimp only [e] at *
    rw [wind]
    split <;> omega
  have a : base (index j n)=j := by
    rw [base,index,show 2*wind j n/2=wind j n by omega,phase e _ b.1 b.2.1]
    dsimp only [e] at *
    rw [zig,wind]
    split <;> split <;> first | omega | split <;> omega
  exact ⟨b.2.2,a,by rw [evenBase _ (by unfold index;omega),Nat.add_sub_cancel,a]⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
