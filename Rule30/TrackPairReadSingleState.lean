import Rule30.TrackPairReadSingleRun

/-! A 39-state Mealy machine on a single bit. Cold states count up
to the first two low samples. Live states count up to 32 and then
track parity. Pending states wait for the two final low samples. -/
namespace Rule30.TrackPairRead.Single.Reader
set_option Elab.async false
set_option maxHeartbeats 2100000

inductive State where
  | cold (i : Fin 3)
  | live (i : Fin 34)
  | pending (second : Bool)
  deriving DecidableEq

open State

def warm (n : Nat) : Fin 3 := ⟨min n 2,by omega⟩
def cap (n : Nat) : Fin 34 := ⟨if n<32 then n else 32+n%2,by split <;> omega⟩

def transition : State → Bool → State × Bool
  | cold i,false => (cold (warm (i.val+1)),false)
  | cold i,true => (if i.val=2 then live 0 else cold 0,false)
  | live i,false => (live (cap (i.val+1)),false)
  | live i,true =>
    (if i.val=32 then pending false else if 2≤i.val then live 0 else cold 0,false)
  | pending _,true => (cold 0,false)
  | pending false,false => (pending true,false)
  | pending true,false => (live 2,true)

def compress (n : Nat) (r b : Bool) : State :=
  if r then
    if b=true ∧ n<2 then pending (decide (n=1)) else live (cap n)
  else cold (warm n)

theorem warmStep (n : Nat) : warm ((warm n).val+1)=warm (n+1) := by
  apply Fin.ext
  simp only [warm]
  omega

theorem capStep (n : Nat) : cap ((cap n).val+1)=cap (n+1) := by
  apply Fin.ext
  simp only [cap]
  repeat' split
  all_goals omega

theorem zero (n : Nat) (r b : Bool) :
    transition (compress n r b) false=
      (compress (n+1) r b, r && b && decide (n=1)) := by
  cases r with
  | false => simp [compress,transition,warmStep]
  | true =>
    cases b with
    | false => simp [compress,transition,capStep]
    | true =>
      by_cases l : n<2
      · rcases (show n=0 ∨ n=1 by omega) with u|u <;> subst n <;> rfl
      simp [compress,l,transition,capStep,show ¬n+1<2 by omega,show n≠1 by omega]

theorem one (n : Nat) (r b : Bool) :
    transition (compress n r b) true=
      (compress 0 (decide (2≤n)) (r && decide (32≤n ∧ n%2=0)),false) := by
  have w : (warm n).val=2 ↔ 2≤n := by simp only [warm];omega
  have x : (cap n).val=32 ↔ 32≤n ∧ n%2=0 := by simp only [cap];split <;> omega
  have y : 2≤(cap n).val ↔ 2≤n := by simp only [cap];split <;> omega
  cases r with
  | false =>
    by_cases l : 2≤n
    · rw [show compress n false b=cold (warm n) from rfl,transition,if_pos (w.mpr l),decide_eq_true l]
      rfl
    rw [show compress n false b=cold (warm n) from rfl,transition,if_neg (mt w.mp l),decide_eq_false l]
    rfl
  | true =>
    by_cases l : 2≤n
    · by_cases g : 32≤n ∧ n%2=0
      · rw [compress,if_pos rfl,if_neg (by omega),transition,if_pos (x.mpr g),
          decide_eq_true l,decide_eq_true g]
        rfl
      rw [compress,if_pos rfl,if_neg (by omega),transition,if_neg (mt x.mp g),if_pos (y.mpr l),
        decide_eq_true l,decide_eq_false g]
      rfl
    rw [decide_eq_false l]
    rcases (show n=0 ∨ n=1 by omega) with u|u <;> subst n <;> cases b <;> rfl

end Rule30.TrackPairRead.Single.Reader
