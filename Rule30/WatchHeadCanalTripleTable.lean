import Rule30.WatchHeadCanalTripleSignal

/-! A variable-length nonempty zero appendant on the unmarked
phase. The raw bits are a single one followed by zeros. The
two instruction lengths are a fixed parameter of the reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
open Compass.Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def zeros (h : Nat) : Word := List.replicate (h+1) false
def high (h : Nat) : Word := true::zeros h
def prog (h : Nat) : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then high h else zeros h⟩
def goal (h : Nat) : Plan.Target :=
  ⟨prog h,⟨0,by change 0<2;decide⟩,h+2,by omega,by
    intro i
    change (if i.val=0 then high h else zeros h).length≤h+2
    split <;> simp [high,zeros]⟩

def weight (h : Nat) := body (zeros h)
def span (h : Nat) := 130*weight h

theorem next (h : Nat) : weight (h+1)=4+8*weight h := by
  rw [weight,zeros,List.replicate_succ,body]
  rfl

theorem grows (h : Nat) : 4*(h+1)≤weight h := by
  induction h with
  | zero => decide
  | succ h ih => rw [next];omega

theorem distinct {i j : Nat} (q : i<j) : span i<span j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have v : span j<span (j+1) := by rw [span,span,next];omega
    by_cases h : i=j
    · rwa [h]
    exact Nat.lt_trans (ih (by omega)) v

theorem signalBits (h : Nat) : Fast.raw (prog h)=true::List.replicate (h+1+(h+1)) false := by
  have e : Fast.raw (prog h)=high h++zeros h := by
    change high h++(zeros h++[])=_
    rw [List.append_nil]
  rw [e,high,zeros,List.cons_append,List.replicate_append_replicate]

theorem dimensions (h : Nat) : Fast.shape (prog h)=[h+2,h+1] := by
  change [(high h).length,(zeros h).length]=_
  simp [high,zeros]

private theorem head : ∀ a b c : Bool, Ray.walk (roof a b c) 31>>>33=1 :=
  by decide +kernel

theorem tail (n : Nat) (a b c : Bool) (i : Nat) :
    frame (board n a b c) 31 (site n+80+1+↑i)=decide (0=i) := by
  have e := (((installed n a b c).run 31).higher 33) i
  rw [head,show site n+48+↑(33:Nat)=site n+80+1 by omega,
    show (1:Nat)=2^0 by decide,Nat.testBit_two_pow] at e
  exact e

theorem header (n h : Nat) (a b c : Bool) : (sender n a b c).Loaded (prog h) := by
  rw [Fast.Clock.Loaded,signalBits]
  apply List.ext_getElem
  · simp [Fast.Clock.table];omega
  intro i hi hj
  simp only [Fast.Clock.table,List.getElem_ofFn]
  change frame (board n a b c) 31 (site n+80+1+↑i)=_
  rw [tail]
  cases i with
  | zero => rfl
  | succ i => rw [List.getElem_cons_succ,List.getElem_replicate];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
