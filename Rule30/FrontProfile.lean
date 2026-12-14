import Rule30.FrontRepeat

/-!
The 390-tick reference shape. The table gives only candidate
positions. The proof independently advances the actual and uncut
Rule 30 rows and checks both the leading difference and the entire
prefix on its left.
-/
namespace Rule30.Rotor.Front
open Ruler

def profile : Nat := 0x86a1a86e1986e198661785a1584e138461183e0d8360b8260781e068160380e017fdfd7f5fb7e5f97ddf57d5f37c9f07b9ee7b1ea7a1e6791e4795e3785e177ddd76dd9765d7755d3749d173dcd735cb725c971dc6721c6719c4709c0701be6f1ba6e1b76d9b46d1b26c1ae6b1aa6a9a8699a4691a26819e6719c669986599665192649906398e6318a62188619846098261583605815fd7d5ed795dd755cd715c56f5bd6d5ad6b5a56759d6558d635855f5755b5655955d575555354d515414f5354d52d4b5254951d495314a521465194551143505414fd3f4f53d4ed394e5374d5344d9344d1324c1304c52f4b52d4ad294a52749d28499284992649123489204811e4791c4691a461164511444d12441104390c4290a421064190440902400ff3f4fb3ecf93dcf53ccf13c4f23c0ee3b8ec3a8e8398e6390e2380df378dc368da360d6358d434cd534cd3344cf334cd32cc931cc5310c3304c12fcbd2ecb92dcb72e0b62d8b42c8b22c0ae2b0ac2a8a8298a6290a4288a02789e27c9d2749b26c9925c95254932448f23c8d23c8d2308a2288821884208812007e1f87c1f07a1e0781d8741c8721c06e1b06a1a46819866194641886017c5e1705c1685816056150521404e1384c1304a128481184611c4510c43108411003f0f83c0ec3e0f03a0e8380d836

def depth (r : Nat) := 2400+((profile >>> (10*r)) &&& 1023)

def Band (r : Nat) :=
  2439+81*r/65≤depth r ∧ depth r≤2461+81*r/65 ∧ depth r<2940

instance (r : Nat) : Decidable (Band r) := by unfold Band;infer_instance

def pairStock := stock ||| (stock <<< 4750)
def pairGround := shift start (-4750)

private theorem stock_high (k : Nat) (h : 4750≤k) : stock.testBit k=false := by
  rw [← packed k,start,if_neg (by omega)]

theorem pair_packed : Packed pairGround (-4750) pairStock := by
  intro i
  rw [pairGround,shift,pairStock,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases lo : i<4750
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,← packed,
      start,start,if_pos (by omega),if_pos (by omega),ground,pattern,pattern,
      show (-4750+(i:Int)+ -4750)%19=(-4750+i)%19 by omega]
  rw [stock_high _ (by omega),Bool.false_or,decide_eq_true (by omega),Bool.true_and,
      ← packed,show -4750+↑(i-4750:Nat)= (-4750:Int)+i+ -4750 by omega]

theorem ground_read (n : Nat) (h : n≤2340) (i : Nat) (l : i≤4750) :
    frame ground n (-4750+i)=(evolve pairStock n).testBit i := by
  rw [← pair_packed.after n i,pairGround,move,shift,before (by omega),ground,iterate_ring,
    pattern,pattern,show (-4750+(i:Int)+ -4750)%19=(-4750+i)%19 by omega]

def LowEq (u v n : Nat) := (u &&& mask n)=(v &&& mask n)

instance (u v n : Nat) : Decidable (LowEq u v n) := by unfold LowEq;infer_instance

theorem LowEq.read {u v n : Nat} (h : LowEq u v n) (i : Nat) (l : i<n) :
    u.testBit i=v.testBit i := by
  have q := congrArg (fun w : Nat => w.testBit i) h
  dsimp only at q
  rw [Nat.testBit_and,Nat.testBit_and,show mask n=Rule30.Plan.Packed.ones _ by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true l,Bool.and_true,Bool.and_true] at q
  exact q

def Leading (r x y : Nat) : Prop :=
  let i := 4750-depth r
  Band r ∧ LowEq x y i ∧ x.testBit i≠y.testBit i

instance (r x y : Nat) : Decidable (Leading r x y) := by unfold Leading;infer_instance

def check (r x y : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (Leading r x y) && check (r+1) (E x) (E y) n

private theorem all {n x y r : Nat} (h : check r x y n=true) (k : Nat) (l : k<n) :
    Leading (r+k) (evolve x k) (evolve y k) := by
  induction n generalizing x y r k with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [show r+(k+1)=r+1+k by omega,evolve,evolve]
      exact ih h.2 _ (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem scanned : check 0 (evolve stock 1950) (evolve pairStock 1950) 390=true := by
  decide +kernel

theorem leading {r : Nat} (h : r<390) :
    Leading r (evolve stock (1950+r)) (evolve pairStock (1950+r)) := by
  rw [evolve_add,evolve_add]
  simpa only [Nat.zero_add] using all scanned r h

theorem band {r : Nat} (h : r<390) : Band r := (leading h).1

def Leftmost (x y : Row) (j : Int) := x j≠y j ∧ ∀ i<j, x i=y i

theorem boundary {r : Nat} (h : r<390) :
    Leftmost (frame base r) (frame ground (1950+r)) (-↑(depth r)) := by
  obtain ⟨b,h1,h2⟩ := leading h
  unfold Band at b
  rw [base,← add]
  have raw (i : Nat) (e : i≤4750) :
      frame start (1950+r) (-4750+i)=(evolve stock (1950+r)).testBit i ∧
      frame ground (1950+r) (-4750+i)=(evolve pairStock (1950+r)).testBit i :=
    ⟨packed.after _ _,ground_read _ (by omega) _ e⟩
  constructor
  · obtain ⟨a,c⟩ := raw (4750-depth r) (by omega)
    rw [show -4750+↑(4750-depth r:Nat)= -↑(depth r) by omega] at a c
    rw [a,c];exact h2
  intro j l
  by_cases low : j< -4750
  · exact before (by omega)
  obtain ⟨a,c⟩ := raw (j+4750).toNat (by omega)
  rw [show -4750+↑(j+4750).toNat=j by omega] at a c
  rw [a,c]
  exact h1.read _ (by omega)

theorem anchor : depth 0=2454 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem one : base (-2454)=true ∧ frame ground 1950 (-2454)=false := by
  rw [show base (-2454)=_ from initial 2296,
    show frame ground 1950 (-2454)=_ from ground_read 1950 (by decide) 2296 (by decide)]
  decide +kernel

end Rule30.Rotor.Front
