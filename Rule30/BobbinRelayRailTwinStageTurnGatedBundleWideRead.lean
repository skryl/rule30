import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideAction

/-!
Read either full count at the return cut. One sequence of dates works
for every legal pair in a given square and either guard command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Reread

def distance (c : Bool) (r : Nat) := if r=0 then 251 else if c then 311 else 304
def backwards (B : Nat) (c : Bool) (r : Nat) := 15*(62+B+r)+distance c r+1
def dateAt (d : Nat) (c : Bool) (r : Nat) := 2^(d+15*r)-(distance c r-27+15*r)
def observeAt (y : Row) (t : Nat) := Rule30.run y t (↑t-907)
def budget (N : Nat) := 13094+293200*N
def initial (N i j : Nat) (c : Bool) (s : Tape) :=
  Double.config (exactTape N i j (wire c s)) (sizeAt N i j)

variable {x s : Tape} {n j i k d r B N : Nat} {a c : Bool} {f : Program}

theorem measured (h : At x (n+1) (train pulse (residual (j != 0) c)
    (j+reserve (j != 0)+3+(62+B)))) (l : r≤j) :
    passes x (backwards B c r) n=(r==j) := by
  cases r with
  | zero =>
    rw [show backwards B c 0=15*(62+B+16)+12 by simp [backwards,distance] <;> omega,passes_add]
    cases j with
    | zero =>
      rw [show 0+reserve (0 != 0)+3+(62+B)=62+B+16+0 by simp [reserve] <;> omega] at h
      cases c <;> exact peek (k:=11) (q:=hot) (splitTrain h) rfl
    | succ j =>
      rw [show j+1+reserve (j+1 != 0)+3+(62+B)=62+B+16+(j+4+1) by
        simp [reserve] <;> omega] at h
      have t := (At.take (a:=pulse) (b:=train pulse (residual (j+1 != 0) c) (j+4))
        (splitTrain h)).1
      exact peek (k:=11) (q:=cold) t rfl
  | succ r =>
    rw [show backwards B c (r+1)=15*(62+B+(r+1)+20)+(if c then 12 else 5) by
      cases c <;> simp [backwards,distance] <;> omega,passes_add]
    have jpos : j≠0 := by omega
    rw [bne_iff_ne.mpr jpos,show j+reserve true+3+(62+B)=62+B+(r+1)+20+(j-(r+1)) by
      simp [reserve] <;> omega] at h
    have t := splitTrain h
    by_cases e : r+1=j
    · rw [e,Nat.sub_self] at t
      rw [e,beq_self_eq_true]
      cases c
      · exact peek (k:=4) (q:=hot) t rfl
      exact peek (k:=11) (q:=hot) t rfl
    rw [show j-(r+1)=j-(r+2)+1 by omega] at t
    have y := (At.take (a:=pulse) (b:=train pulse (residual true c) (j-(r+2))) t).1
    rw [show (r+1==j)=false by simp [e]]
    cases c
    · exact peek (k:=4) (q:=warm) y rfl
    exact peek (k:=11) (q:=cold) y rfl

theorem dateEq (u : 1242+15*B≤d) (c : Bool) (r : Nat) :
    dateAt d c r=finish B+date (d+15*r) (backwards B c r) := by
  have y := Nat.lt_two_pow_self (n:=d+15*r)
  have h : 251≤distance c r ∧ distance c r≤311 := by
    unfold distance;split <;> first | decide | split <;> decide
  unfold dateAt finish date backwards
  omega

theorem cell (x : Tape) (n t : Nat) :
    observeAt (Double.config x n) t=steps x t (n+1314) := by
  rw [observeAt,Double.translate,←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

namespace Ready

theorem inverse (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i) (u : r≤j) :
    passes (steps x (finish B)) (backwards B c r) (n+1314)=(r==j) :=
  measured (p.returned l).1.backward u

theorem rearRead (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i)
    (u : r≤j) (v : n+1315≤d) (w : 1242+15*B≤d) :
    observeAt (Double.config x n) (dateAt d c r)=(r==j) := by
  have z : distance c r≤311 := by
    unfold distance;split <;> first | decide | split <;> decide
  have y : backwards B c r≤d+15*r := by unfold backwards;omega
  rw [cell,dateEq w,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  exact p.inverse l u

theorem frontRead (p : Ready x n (B+i) j a (wire c s)) (l : Rear.cost j≤i)
    (u : r≤i-Rear.cost j) :
    observeAt (Double.config x n) (finish B+15*r)=(r != i-Rear.cost j) := by
  have e := (p.returned l).1.forward
  have z : Primed (steps x (finish B)) (n+1315) pulse (15*(0+(i-Rear.cost j))) (lead c) := by
    rw [Nat.zero_add];exact e
  have h := (sample (a:=⟨i-Rear.cost j,c⟩) (j:=0) (by omega) z).1 r u
  change steps (steps x (finish B)) (0+15*r) (n+1315-1)=_ at h
  rw [Nat.zero_add,show n+1315-1=n+1314 by omega,←steps_add] at h
  rw [cell]
  exact h

end Ready

theorem sized (u : i≤N) (v : j≤N) :
    sizeAt N i j+1315≤budget N ∧ 1242+15*bias N≤budget N := by
  unfold sizeAt depthAt last Stage.ray Double.Exact.pre Double.Exact.post budget bias Double.Exact.bias
  omega

theorem shared (u : i≤N) (v : j≤N) (c : Bool) (s : Tape) :
    let y := initial N i j c s
    let B := bias N
    let z := (i-Rear.cost j==0)
    (rayBit y (808+15*B)=false ↔ i=0 ∧ j≠0) ∧
    (Rear.cost j≤i →
      (Rule30.run y (824+15*B) (111+15*(B:Int))=z ∧
       Rule30.run y (826+15*B) (110+15*(B:Int))=(z ^^ c)) ∧
      (∀r≤i-Rear.cost j,observeAt y (finish B+15*r)=(r != i-Rear.cost j)) ∧
      (∀r≤j,observeAt y (dateAt (budget N) c r)=(r==j))) := by
  have p := square u v (wire c s)
  obtain ⟨d,w⟩ := sized u v
  exact ⟨p.toInput.debit,fun l => ⟨p.signal l,fun _ h => p.frontRead l h,
    fun _ h => p.rearRead l h d w⟩⟩

end Reread

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
