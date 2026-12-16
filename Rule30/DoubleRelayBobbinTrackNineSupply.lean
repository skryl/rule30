import Rule30.DoubleRelayBobbinTrackNineSignal

/-! For every desired number of timing choices there is a single common tape width. The binary controls are read directly from the indicated X records. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

def spread : Word → Word
  | [] => []
  | [b] => [b]
  | b::c::u => b::false::spread (c::u)

theorem select (e : Word) : thin (spread e)=e ∧ (spread e).length=2*e.length-1 := by
  induction e using spread.induct with
  | case1 => exact ⟨rfl,rfl⟩
  | case2 b => exact ⟨rfl,rfl⟩
  | case3 b c u ih =>
    rw [spread,thin,ih.1,List.length_cons,List.length_cons,ih.2]
    simp;omega

theorem powers (j : Nat) : ∃U k,5≤U ∧ 4*j≤U ∧ 9*U+1=2^k := by
  induction j with
  | zero => exact ⟨7,6,by decide,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨U,k,l,t,g⟩ := ih
    refine ⟨64*U+7,k+6,by omega,by omega,?_⟩
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide];omega

theorem supply (j : Nat) : ∃m,∀e : Word,e.length=j → ∀b : Bool,
    Layout (spread (program b e m)) b e m := by
  obtain ⟨U,k,l,t,g⟩ := powers j
  refine ⟨U-j,fun e v b => ?_⟩
  have a : extent e (U-j)=U := by unfold extent;omega
  refine ⟨?_,(select _).1,by omega,by omega,k,by omega⟩
  rw [(select _).2,size,width];omega

theorem controlAt (h : Layout w b e m) : w[2]?=some b := by
  rw [←show 2*1=2 from rfl,←thin_at,h.select]
  rfl

private theorem valueAt (e : Word) (i : Nat) (u : i<e.length) :
    (controls e)[2*i]?=e[i]? := by
  induction e generalizing i with
  | nil => simp at u
  | cons x e ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (x::true::controls e)[2*(i+1)]?=(x::e)[i+1]?
      rw [Nat.mul_succ,List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ]
      exact ih _ (by simp at u;omega)

theorem recordAt (h : Layout w b e m) (a : i<e.length) : w[4+4*i]?=e[i]? := by
  rw [show 4+4*i=2*(2*i+2) by omega,←thin_at,h.select,program,List.getElem?_cons_succ,
    List.getElem?_cons_succ,List.getElem?_append_left (by rw [controlLength];omega)]
  exact valueAt _ _ a

end Rule30.DoubleRelay.Bobbin.Track.Nine
