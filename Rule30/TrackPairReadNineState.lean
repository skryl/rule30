import Rule30.TrackPairReadNineResult

/-! A nine-state Mealy detector for 001 followed by at least three
zeros and then 100. It reports on the last zero even when the next
match overlaps. -/
namespace Rule30.TrackPairRead.Nine.Reader
open Single.Reader (zeros ready warm warmStep preceding eligible)
set_option Elab.async false
set_option maxHeartbeats 1900000

inductive State where
  | cold (i : Fin 3)
  | live (i : Fin 4)
  | pending (second : Bool)
  deriving DecidableEq

open State

def cap (n : Nat) : Fin 4 := ⟨min n 3,by omega⟩

def transition : State → Bool → State × Bool
  | cold i,false => (cold (warm (i.val+1)),false)
  | cold i,true => (if i.val=2 then live 0 else cold 0,false)
  | live i,false => (live (cap (i.val+1)),false)
  | live i,true =>
    (if i.val=3 then pending false else if i.val=2 then live 0 else cold 0,false)
  | pending _,true => (cold 0,false)
  | pending false,false => (pending true,false)
  | pending true,false => (live 2,true)

def compress (n : Nat) (r b : Bool) : State :=
  if r then
    if b=true ∧ n<2 then pending (decide (n=1)) else live (cap n)
  else cold (warm n)

theorem capStep (n : Nat) : cap ((cap n).val+1)=cap (n+1) := by
  apply Fin.ext
  simp only [cap]
  omega

theorem zero (n : Nat) (r b : Bool) :
    transition (compress n r b) false=
      (compress (n+1) r b,r && b && decide (n=1)) := by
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
      (compress 0 (decide (2≤n)) (r && decide (3≤n)),false) := by
  by_cases a : 3≤n
  · cases r <;> simp [compress,transition,cap,warm,a,show 2≤n by omega,
      show ¬n<2 by omega,Nat.min_eq_right]
    intro v;exact False.elim (v rfl)
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with h|h|h <;> subst n <;>
    cases r <;> cases b <;> rfl

variable (f : Nat → Bool)

def stop (v : Nat) := f v && ready f v && decide (3≤zeros f v)

def last : Nat → Bool
  | 0 => false
  | t+1 => if f t then stop f t else last t

theorem ended (v : Nat) :
    report f v ↔ stop f v=true ∧ f (v+1)=false ∧ f (v+2)=false := by
  simp only [stop,Bool.and_eq_true,eligible,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,_,_,g,h,l⟩,u,⟨a,b,c,d,_,_⟩,k,q⟩
    have n := Single.Reader.length f (by omega : u<v) d q
    exact ⟨⟨⟨g,u,by omega,d,(preceding ..).mpr ⟨a,b,c⟩,q,n⟩,by omega⟩,h,l⟩
  rintro ⟨⟨⟨g,u,k,d,p,q,n⟩,y⟩,h,l⟩
  obtain ⟨a,b,c⟩ := (preceding ..).mp p
  exact ⟨⟨by omega,q _ (by omega) (by omega),q _ (by omega) (by omega),g,h,l⟩,
    u,⟨a,b,c,d,q _ (by omega) (by omega),q _ (by omega) (by omega)⟩,by omega,q⟩

end Rule30.TrackPairRead.Nine.Reader
