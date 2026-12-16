import Rule30.DrumEastLampDoubleCheck

/-! Nine slots implement every input-selected four-state map.
The two raw input positions are independent of the selected maps. -/
namespace Rule30.DrumEast.Lamp.Branch.Double
open Short (lane fillBit low high)
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

def code (f : Transition) (d : Bool) (i : Nat) :=
  if i=8 then (6,false) else decode (reads i) (select (layer i) (lane f)) d

def program (fs : Tables) (s : Nat → Bool) : Program :=
  fun i => code (fs (i/9)) (s (i/9)) (i%9)

theorem dependence (f : Transition) (i : Nat) :
    code f false i≠code f true i ↔ i=2 ∨ i=5 := by
  by_cases h : i=2 ∨ i=5
  · have r : reads i=true := by simp [reads,h]
    simp [code,show i≠8 by omega,r,decode,h]
  have r : reads i=false := by simp [reads];omega
  simp [code,r,decode,h]

theorem transition {p : Program} {j : Nat} {f : Transition} {d : Bool}
    (h : ∀i,i<9 → p (j+i)=code f d i) (a b : Bool) :
    let q := state p a b j
    state p a b (j+9)=f d q.1 q.2 := by
  let q := state p a b j
  let i := lane f
  have atStep (k : Nat) (l : k≤8) :
      let z := simulate d q.1 q.2 k
      state p a b (j+k)=(z.1.testBit i.val,z.2.testBit i.val) := by
    induction k with
    | zero =>
      dsimp only [simulate]
      rw [fillBit,fillBit];rfl
    | succ k ih =>
      dsimp only at ih ⊢
      rw [← Nat.add_assoc,state,h k (by omega),ih (by omega),simulate]
      dsimp only
      rw [outBit,code,if_neg (by omega)]
      rfl
  have e := certified d q.1 q.2
  dsimp only at e
  have u := congrArg (fun w => Nat.testBit w i.val) e.2
  dsimp only at u
  rw [Nat.testBit_xor,high] at u
  rw [state,h 8 (by decide),atStep 8 (by decide)]
  dsimp only
  have g (x y : Bool) :
      step (code f d 8).1 (code f d 8).2 (x,y)=(y,xor x y) := by
    rw [code,if_pos rfl]
    exact (show ∀x y : Bool,step 6 false (x,y)=(y,xor x y) by decide) _ _
  rw [g,u,e.1,low]

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j t : Nat)

theorem atSlot (i : Nat) (l : i<9) :
    program fs s (9*j+i)=code (fs j) (s j) i := by
  rw [program,show (9*j+i)/9=j by omega,show (9*j+i)%9=i by omega]

theorem command (i : Nat) (r : i=2 ∨ i=5) :
    let c := program fs s (9*j+i)
    16≤c.1 ∧ c.2=s j := by
  rw [atSlot fs s j i (by omega),code,if_neg (by omega)]
  exact (coded ..).2 (by simp [reads,r])

theorem inputs :
    let x := row (program fs s) a b tail
    x (-35626-112860*(j:Int))=s j ∧ x (-73246-112860*(j:Int))=s j := by
  have h (i : Nat) (r : i=2 ∨ i=5) :=
    (Branch.literal (program fs s) a b tail (9*j+i) (command fs s j i r).1).trans
      (command fs s j i r).2
  exact ⟨Eq.trans (congrArg _ (by omega)) (h 2 (Or.inl rfl)),
    Eq.trans (congrArg _ (by omega)) (h 5 (Or.inr rfl))⟩

theorem boundary (i : Nat) : (program fs s i).1=6 ↔ i%9=8 := by
  dsimp only [program,code]
  split
  · simp_all
  rename_i h
  exact iff_of_false (coded ..).1 h

theorem trajectory : state (program fs s) a b (9*j)=runState fs s a b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,transition (atSlot fs s j),ih,runState]

def tick (j : Nat) := 75887+77220*j

theorem clock : observes (view (row (program fs s) a b tail) t)=true ↔ ∃j,t=tick j := by
  rw [classified]
  constructor
  · rintro ⟨i,l,h⟩
    rw [boundary] at h
    exact ⟨i/9,by unfold tick;omega⟩
  rintro ⟨i,rfl⟩
  exact ⟨9*i+8,by unfold tick;omega,(boundary ..).mpr (by omega)⟩

theorem pair :
    let z := view (row (program fs s) a b tail) (tick j)
    (z 76,z 81)=runState fs s a b (j+1) := by
  have h := picture (program fs s) a b tail (9*j+8) ((boundary ..).mpr (by omega))
  dsimp only at h ⊢
  rw [show 7247+8580*(9*j+8)=tick j by unfold tick;omega,
    show 9*j+8+1=9*(j+1) by omega,trajectory] at h
  exact Prod.ext h.2.1 h.2.2

theorem accepts (accept : Pair → Bool) :
    test accept (view (row (program fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [test,Bool.and_eq_true,clock]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,by rwa [pair] at h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨⟨i,rfl⟩,by rw [pair,h]⟩

theorem reuse :
    let x := row (program fs s) a b tail
    let z := view x (tick j)
    let y := view x (tick (j+1))
    (y 76,y 81)=fs (j+1) (s (j+1)) (z 76) (z 81) := by
  have h := pair fs s a b tail j
  dsimp only at h ⊢
  rw [pair,runState]
  exact congrArg (fun q : Pair => fs (j+1) (s (j+1)) q.1 q.2) h.symm

theorem physical :
    let x := row (program fs s) a b tail
    let q := runState fs s a b (j+1)
    view x (70512+77220*j) 517=q.1 ∧ view x (79092+77220*j) 517=q.2 := by
  have e := trajectory fs s a b (j+1)
  rw [show 9*(j+1)=9*j+8+1 by omega] at e
  have u := port (program fs s) a b tail (9*j+7)
  have v := port (program fs s) a b tail (9*j+8)
  rw [show 10452+8580*(9*j+7)=70512+77220*j by omega] at u
  rw [show 10452+8580*(9*j+8)=79092+77220*j by omega] at v
  exact ⟨u.trans (congrArg Prod.fst e),v.trans (congrArg Prod.snd e)⟩

end Rule30.DrumEast.Lamp.Branch.Double
