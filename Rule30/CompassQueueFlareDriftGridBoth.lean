import Rule30.CompassQueueFlareDriftGridHalt

/-! One fixed tape format for the short and long marks. Each original bit owns its own physical cell. The start and the patch size depend on width alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)
variable {w : Word} {k : Nat}

def variant (m i : Nat) (b : Bool) := pairs i ++ ([true,b] ++ pairs (m-i))
def limit (m i : Nat) (b : Bool) := if b then Scan.span m i else span m i

def second (w : Word) (i : Nat) := w[2*i+1]?.getD true
def knob (w : Word) (k : Nat) :=
  let a := 5*Scan.width w+3
  if a≤k ∧ (k-a)%2=0 then !(second w ((k-a)/2))
  else if a+3≤k then Scan.tap w ((k-(a+3))/2) else false

def strip (w : Word) := List.ofFn fun k : Fin (7*Scan.width w+7) => knob w k.val
def both := compose code strip

theorem row (w : Word) : both.row w=code.row (strip w) := comp code strip w

theorem fixed (w : Word) : both.start w=597 ∧ (both.data w).length=429*(7*Scan.width w+7)+2 ∧
    both.left.bits.length=143 ∧ both.right.bits.length=143 := by
  simp only [both,compose,code,strip,Drift.west,Drift.east,List.length_ofFn]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem shortPin (e : i≤Scan.width w) :
    slot (strip w) (span (Scan.width w) i)=(!second w i) := by
  have a : span (Scan.width w) i<(strip w).length := by
    rw [strip,List.length_ofFn];unfold span;omega
  rw [slot,List.getElem?_eq_getElem a]
  simp only [strip,List.getElem_ofFn,knob,Option.getD]
  rw [if_pos (by unfold span;omega),show (span (Scan.width w) i-(5*Scan.width w+3))/2=i by
    unfold span;omega]

theorem longPin (e : i≤Scan.width w) :
    slot (strip w) (Scan.span (Scan.width w) i)=Scan.tap w i := by
  have a : Scan.span (Scan.width w) i<(strip w).length := by
    rw [strip,List.length_ofFn];unfold Scan.span;omega
  rw [slot,List.getElem?_eq_getElem a]
  simp only [strip,List.getElem_ofFn,knob,Option.getD]
  rw [if_neg (by unfold Scan.span;omega),if_pos (by unfold Scan.span;omega),
    show (Scan.span (Scan.width w) i-(5*Scan.width w+3+3))/2=i by unfold Scan.span;omega]

theorem physical (e : i≤Scan.width w) :
    both.row w (mark (span (Scan.width w) i))=second w i ∧
    both.row w (mark (Scan.span (Scan.width w) i))=(!Scan.tap w i) := by
  rw [row,encoded,direct,direct,shortPin e,longPin e,Bool.not_not]
  exact ⟨rfl,rfl⟩

theorem width (l : i≤m) : Scan.width (variant m i b)=m := by
  simp only [Scan.width,variant,List.length_append,Scan.pairs_length,
    List.length_cons,List.length_nil]
  omega

theorem ordinary (m i : Nat) : second (pairs m) i=true := by
  induction m generalizing i with
  | zero => simp [pairs,second]
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [second,show 2*(i+1)+1=2*i+1+1+1 by omega,pairs]
      exact ih i

theorem contacts (m i : Nat) (b : Bool) (k : Nat) :
    Scan.tap (variant m i b) k=decide (i=k) ∧
      second (variant m i b) k=(if i=k then b else true) := by
  induction i generalizing m k with
  | zero =>
    cases k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      rw [variant,pairs,List.nil_append,List.cons_append,List.cons_append,List.nil_append,
        Scan.tap,second,show 2*(k+1)=2*k+1+1 by omega,if_neg (by omega),
        decide_eq_false (by omega : 0≠k+1)]
      exact ⟨Scan.plain m k,ordinary m k⟩
  | succ i ih =>
    cases k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      rw [variant,pairs,List.cons_append,List.cons_append,Scan.tap,second,
        show 2*(k+1)=2*k+1+1 by omega,
        show m-(i+1)=m-1-i by omega]
      simp only [Nat.succ.injEq]
      exact ih (m-1) k

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
