import Rule30.TrackQuorumBankTrace
import Rule30.TrackQuorumDFAPredict

/-! Tests of a general-purpose one-column predictor for the hidden
right half. Only finitely many sites west of the cut, including
the cut itself, can be changed. Such edits need not be Queue words. -/
namespace Rule30.TrackQuorum.Bank.Cost
open Ruler (frame front)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def Edit (x y : Row) (s n : Nat) :=
  ∀j : Int,j≤-((s+n:Nat):Int) ∨ -(s:Int)<j → y j=x j

def West (x y : Row) := ∃n,Edit x y 0 n

def Extend (x y : Row) (s : Nat) := ∀j : Int,-(s:Int)<j → y j=x j

def flip (x : Row) (i : Int) : Row := fun j => if j=i then !x i else x j

variable {x y z : Row} {s n t d : Nat}

theorem changed (x : Row) (j : Int) : Rightmost (flip x j) x j := by
  exact ⟨by simp [flip],fun i h => if_neg (by omega)⟩

theorem Edit.later (h : Edit x y s n) : Extend x y s := fun j l => h j (.inr l)

theorem Edit.west (h : Edit y z s n) (a : West x y) : West x z := by
  obtain ⟨m,l⟩ := a
  refine ⟨m+s+n,fun j u => ?_⟩
  rw [h j (by omega),l j (by omega)]

theorem unchanged (x : Row) : West x x := ⟨0,fun _ _ => rfl⟩

theorem Extend.same (a : Extend x y s) (t : Nat) (j : Int) (l : t-j<s) :
    run y t j=run x t j := by
  apply light_cone
  intro i b _
  exact a i (by omega)

theorem Extend.before (a : Extend x y s) (l : t<s) : run y t 0=run x t 0 :=
  a.same _ _ (by omega)

/-- Specify one sample on each successive ray, in any order of times.
Only one new initial bit is used per sample. -/
theorem force (x : Row) (s n : Nat) (time : Nat → Nat) (bits : Nat → Bool) :
    ∃y,Edit x y s n ∧
      ∀d,s≤d → d<s+n → run y (time d) (↑(time d)-(d:Int))=bits d := by
  classical
  induction n with
  | zero => exact ⟨x,fun _ _ => rfl,fun _ _ l => by omega⟩
  | succ n ih =>
    obtain ⟨y,e,a⟩ := ih
    let r := s+n
    let t := time r
    by_cases k : run y t (↑t-(r:Int))=bits r
    · refine ⟨y,fun j h => e j (by omega),fun d l b => ?_⟩
      by_cases c : d=r
      · rw [c];exact k
      exact a _ l (by unfold r at c;omega)
    let z := flip y (-(r:Int))
    have g := changed y (-(r:Int))
    refine ⟨z,fun j h => ?_,fun d l b => ?_⟩
    · unfold z flip
      rw [if_neg (by unfold r;omega),e j (by omega)]
    by_cases c : d=r
    · rw [c]
      have w := (front g t).1
      rw [frame,frame,show -(r:Int)+↑t=↑t-(r:Int) by omega] at w
      change run z t (↑t-(r:Int))=bits r
      exact (Bool.eq_not_of_ne w).trans (by rw [Bool.eq_not_of_ne k,Bool.not_not])
    have h : d<s+n := by unfold r at c;omega
    rw [←a d l h]
    apply light_cone
    intro j w _
    exact g.2 j (by unfold r;omega)

theorem feed (x : Row) (s n : Nat) (f : Nat → Bool) :
    ∃y,Edit x y s n ∧ ∀d,s≤d → d<s+n → run y d 0=f d := by
  simpa using force x s n id f

/-- Realize all T hidden bits at date T and then impose any desired
common continuation of the measured column for another n ticks. -/
theorem load (x : Row) (T n : Nat) (v f : Nat → Bool) :
    ∃y,Edit x y 0 (T+n) ∧
      (∀j : Nat,0<j → j≤T → run y T j=v j) ∧
      (∀k,k<n → run y (T+k) 0=f k) := by
  obtain ⟨y,e,a⟩ := force x 0 (T+n) (fun d => if d<T then T else d)
    (fun d => if d<T then v (T-d) else f (d-T))
  refine ⟨y,e,fun j h l => ?_,fun k h => ?_⟩
  · have g := a (T-j) (by omega) (by omega)
    rw [if_pos (by omega),if_pos (by omega),show (T:Int)-↑(T-j:Nat)=j by omega,
      show T-(T-j)=j by omega] at g
    exact g
  have g := a (T+k) (by omega) (by omega)
  rw [if_neg (by omega),if_neg (by omega),Int.sub_self,show T+k-T=k by omega] at g
  exact g

end Rule30.TrackQuorum.Bank.Cost
