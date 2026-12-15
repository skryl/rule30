import Rule30.WatchHeadCanalSquareResult

/-! The grid size controls the number of generated halving passes.
Each of them occurs in the physical loaded Queue before its contact. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Depth (rounds core Walk)
set_option maxRecDepth 4500

theorem divisible (n t : Nat) (h : 2^t∣side n) : t≤rounds n := by
  induction t generalizing n with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨q,a⟩ := h
    rw [Nat.pow_succ',Nat.mul_assoc,side] at a
    have v : n=2*(n/2)+1 := by omega
    have l : 2^t∣side (n/2) := ⟨q,by unfold side;omega⟩
    rw [v,(Depth.odd _).2]
    exact Nat.succ_le_succ (ih _ l)

theorem power {n d q : Nat} (h : n+1=2^d*q) (l : q%2=1) : rounds n=d := by
  induction d generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h
    rw [show n=2*(n/2) by omega,(Depth.even _).2]
  | succ d ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have e : n/2+1=2^d*q := by omega
    rw [show n=2*(n/2)+1 by omega,(Depth.odd _).2,ih e]

theorem depth (n : Nat) : rounds (baseIndex n)=3*rounds n+1 := by
  let c := core n+1
  have e : side n=2^rounds n*c := (Depth.factor n).2.2.symm
  apply power (q:=c*c*c)
  · rw [expand,armSize,volume,area,e,Nat.pow_succ',
      show 3*rounds n=rounds n+rounds n+rounds n by omega,Nat.pow_add,Nat.pow_add]
    ac_rfl
  have u : c%2=1 := by have := (Depth.factor n).2.1;unfold c;omega
  rw [Nat.mul_mod,Nat.mul_mod c c,u]

def atRound (n k j : Nat) := size n+56*(baseIndex n-k)+14*j
def phaseState (k : Nat) := Ratio.stage (3*(k+1)) (k+1)

variable (n j : Nat) (l : j≤rounds (baseIndex n))
include l

theorem descent :
    ∃k,k≤baseIndex n ∧ baseIndex n+1=2^j*(k+1) ∧
      rounds k+j=rounds (baseIndex n) ∧ core k=core (baseIndex n) ∧
      Walk (CTS.initial program (intact n)) (atRound n k j) (phaseState k) := by
  induction j with
  | zero =>
    refine ⟨baseIndex n,Nat.le_refl _,by simp,rfl,rfl,?_⟩
    rw [atRound,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact initial _
  | succ j ih =>
    obtain ⟨k,h,e,r,c,w⟩ := ih (by omega)
    have f : k=2*(k/2)+1 := by
      by_cases g : k%2=0
      · have u : rounds k=0 := by rw [show k=2*(k/2) by omega,(Depth.even _).2]
        omega
      omega
    let z := k/2
    have p : k=2*z+1 := f
    have a : rounds z+1=rounds k := by rw [p,(Depth.odd _).2]
    have b : core z=core k := by rw [p,(Depth.odd _).1]
    have s : atRound n z (j+1)=atRound n k j+7*(2*(3*(z+1)+(z+1))+2) := by
      unfold atRound;omega
    refine ⟨z,by omega,?_,by omega,b.trans c,?_⟩
    · rw [e,p,Nat.pow_succ,Nat.mul_assoc,show 2*z+1+1=2*(z+1) by omega]
    rw [phaseState,p,show 3*(2*z+1+1)=2*(3*(z+1)) by omega,
      show 2*z+1+1=2*(z+1) by omega] at w
    rw [s,p]
    exact w.compose (Ratio.halves (3*(z+1)) (z+1))

theorem generatedAt :
    let q := Pivot.clock n (intact n)
    ∃k,armSize n=2^j*(k+1) ∧
      let i := atRound n k j
      let u := elapsed program (intact n) i
      i<index n ∧ u<age n ∧ q.State (phaseState k) u ∧
      q.parse (q.row u) (3*i) (phaseState k).tape=true := by
  obtain ⟨k,_,e,_,c,w⟩ := descent n j l
  have g : atRound n k j<index n := by
    have a := (Depth.factor k).1
    simp only [atRound,index,Ratio.delay]
    omega
  have f := Pivot.advancing n (intact n) (.inl (.inl rfl)) _
    (fun _ => Nat.le_of_lt g)
  dsimp only at f ⊢
  have a : state program (intact n) (atRound n k j)=phaseState k := w.1
  have h := Focus.Path.earlier (Pivot.loaded n (intact n)) rfl (path n).live g
  rw [a] at f
  rw [expand] at e
  exact ⟨_,e,g,by rw [ageEq];exact h,f.1,f.2.1⟩

end Rule30.SparseTag.Square
