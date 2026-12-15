import Rule30.CompassBellCrestGridSeriesHead

/-!
Recover the clock from the first C run. A common block size
then permits one local operand count per stage. The installer
uses the complete list, without a least-index query.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

def clockRun : Word → Nat
  | true::_::_::_::_::_::_::_::_::_::_::_::w => clockRun w+1
  | _ => 0

theorem prefixRun (m : Nat) (w : Word) : clockRun (copies C m++false::w)=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copies,List.append_assoc]
    exact congrArg Nat.succ ih

theorem headRun (a : Input) (w : Word) : clockRun (a.seed++w)=3^a.h := by
  have e : ∃ u,pair a.data=false::u := by
    rw [unroll]
    cases b : a.m with
    | succ k => exact ⟨_,rfl⟩
    | zero =>
      cases g : a.n with
      | succ k => exact ⟨_,rfl⟩
      | zero =>
        obtain ⟨k,t⟩ : ∃ k,2^a.h-0=k+1 := ⟨2^a.h-1,by have := Nat.two_pow_pos a.h;omega⟩
        rw [t]
        exact ⟨_,rfl⟩
  obtain ⟨v,q⟩ := e
  simp only [Input.seed,tape,q,List.append_assoc,List.cons_append,prefixRun]

def getH (w : Word) := depth (clockRun w)
def blockSize (h : Nat) := unit h h 0
def sample (h : Nat) (w : Word) := w.take (blockSize h)
def skip (h : Nat) (w : Word) := w.drop (43*blockSize h)
def operands (h : Nat) : Nat → Word → List Nat
  | 0,_ => []
  | k+1,w => port h (leftCount (sample h w))::operands h k (skip h w)

theorem readOne (a : Input) (us : List Input) :
    sample a.h (line (a::us) a.h 0)=a.seed ∧
      skip a.h (line (a::us) a.h 0)=line us a.h 0 := by
  have q : (tile a a.h 0).length=blockSize a.h := tileSize a _ _
  change sample a.h (copies (tile a a.h 0) 43++line us a.h 0)=_ ∧
    skip a.h (copies (tile a a.h 0) 43++line us a.h 0)=_
  constructor
  · rw [sample,copies,List.append_assoc,List.take_left' q];rfl
  rw [skip,List.drop_left' (by rw [Split.size,q])]

theorem parse {h : Nat} {us : List Input} (e : Uniform us h) :
    operands h us.length (line us h 0)=us.map (fun a => port h a.m) := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    have l := e a (by simp)
    have q := readOne a us
    rw [l] at q
    rw [List.length_cons,operands,q.1,q.2,leftCorrect,ih (fun b p => e _ (by simp [p]))]
    rfl

namespace Bank
variable (a : Bank)
theorem firstTile : ∃ v us,a.stages=v::us ∧ v.h=a.h ∧ v.n=a.n := by
  have k : ∀ w, ∃ v us,series a.h a.n 0 w=v::us ∧ v.h=a.h ∧ v.n=a.n := by
    intro w
    cases w <;> exact ⟨_,_,rfl,rfl,Nat.min_eq_left a.bound⟩
  exact k a.mask

theorem readHeight : getH a.seed=a.h := by
  obtain ⟨v,us,e,q,_⟩ := a.firstTile
  rw [getH,seed,e,←q]
  change depth (clockRun (copies (tile v v.h 0) 43++line us v.h 0))=_
  rw [copies,List.append_assoc]
  change depth (clockRun (v.seed++_))=_
  rw [headRun,depthPow]

theorem readBound : rightCount (sample a.h a.seed)=a.n := by
  obtain ⟨v,us,e,q,r⟩ := a.firstTile
  rw [seed,e,←q,(readOne v us).1,rightCorrect,r]

end Bank
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
