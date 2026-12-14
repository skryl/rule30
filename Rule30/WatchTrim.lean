import Rule30.WatchRotation

/-!
Track up to three candidate right words. When an unseen bit
would make more candidates, discard the last tracked bit.
This proves transfers beyond the elementary cone bound.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store

structure Prefix where
  width : Nat
  data : List Nat

namespace Prefix

def has (p : Prefix) (x : Nat) := x%2^p.width∈p.data

def next (p : Prefix) (c : Bool) : Prefix :=
  let n := p.width
  let s := Banks.expand n c p.data
  if s.length≤3 then ⟨n,s⟩
  else ⟨n-1,Banks.compact (s.map (· % 2^(n-1)))⟩

theorem include_next {p : Prefix} {x : Nat} (h : p.has x) (c : Bool) :
    (p.next c).has (tick c x) := by
  have a := Banks.expanded (n:=p.width) (s:=p.data) h c
  simp only [next]
  split
  · exact a
  apply Banks.covered
  apply List.mem_map.mpr
  refine ⟨_,a,?_⟩
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.sub_le _ _))

def check (test : Nat → Bool) : List Bool → Prefix → Bool
  | [],p => decide (13≤p.width) && p.data.all test
  | c::cs,p => decide (0<p.width) && (c || p.data.all (fun i => !i.testBit 0)) &&
      check test cs (p.next c)

theorem sound {p : Prefix} {x : Nat} {test : Nat → Bool} (bits : List Bool)
    (h : p.has x) (a : check test bits p=true) :
    allowed bits x=true ∧ ∃ z, Match (feed bits x) z 13 ∧ test z=true := by
  induction bits generalizing p x with
  | nil =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    exact ⟨rfl,_,(initial x p.width).restrict a.1,a.2 _ h⟩
  | cons c cs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    have b : (c || !x.testBit 0)=true := by
      rw [initial x p.width 0 a.1.1]
      cases e : c
      · have i := a.1.2
        rw [e,Bool.false_or,List.all_eq_true] at i
        exact i _ h
      rfl
    rw [allowed,b,Bool.true_and,feed]
    exact ih (include_next h c) a.2

end Prefix
end Rule30.Watched.Control.Twelve.Quarter
