import Rule30.GridRevisitMajorityScript

/-!
The script is loaded at tick zero. Each operand is one literal cell and no operand influences any other site of the initial row.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Script
variable {p q : List Op} {u : Input}

def pick : List Op → Nat → Nat → Option Nat
  | [],_,_ => none
  | o::v,n,i => if i=n+o.pin then some 0 else (pick v (n+246) i).map Nat.succ

theorem map (p : List Op) (u v : Input) (s : Tape) (q : Prefix w n) (h : 2≤n) (i : Nat) :
    steps (w (Signed.stock p u s)) 8 i=
      match pick p n i with
      | some j => u j
      | none => steps (w (Signed.stock p v s)) 8 i := by
  induction p generalizing u v w n with
  | nil => rfl
  | cons o p ih =>
    have c := congrFun (o.literal q h (u 0) (v 0) (Signed.stock p (tailIn u) s)) i
    rw [RingScan.replace] at c
    rw [Signed.stock,Signed.stock,pick,c]
    split
    · rfl
    rw [ih _ (tailIn v) (q.thenDo (o.fixed (v 0))) (by omega)]
    cases pick p (n+246) i <;> rfl

theorem unique (p : List Op) (n i : Nat) (h : j<p.length) :
    pick p n i=some j ↔ i=n+246*j+p[j].pin := by
  induction p generalizing n j with
  | nil => simp at h
  | cons o p ih =>
    rw [pick]
    cases j with
    | zero => simp
    | succ j =>
      have g : j<p.length := by simpa using h
      have z := o.fits
      split
      · simp
        omega
      rw [show (pick p (n+246) i).map Nat.succ=some (j+1) ↔ pick p (n+246) i=some j by
        cases pick p (n+246) i <;> simp,ih _ g,List.getElem_cons_succ]
      omega

theorem range (p : List Op) (n i : Nat) (e : pick p n i=some j) : j<p.length := by
  induction p generalizing n j with
  | nil => simp [pick] at e
  | cons o p ih =>
    rw [pick] at e
    split at e
    · simp at e;subst j;simp
    cases a : pick p (n+246) i with
    | none => simp [a] at e
    | some k => simp [a] at e; subst j; simpa using ih _ a

def pin (p : List Op) (j : Fin p.length) : Int :=
  ↑(center p.length)-↑(72+246*j.val+p[j.val].pin:Nat)

theorem locate (p : List Op) (j : Fin p.length) :
    -↑(date p.length)≤pin p j ∧ pin p j≤↑(center p.length) := by
  have z := p[j.val].fits
  have u := j.isLt
  unfold pin date center
  omega

theorem distinct (p : List Op) (j k : Fin p.length) : pin p j=pin p k ↔ j=k := by
  refine ⟨?_,fun a => by rw [a]⟩
  have f := p[j.val].fits
  have g := p[k.val].fits
  intro a
  apply Fin.ext
  unfold pin at a
  omega

theorem valueAt (p : List Op) (u : Input) (j : Fin p.length) : row p u (pin p j)=u j := by
  have g := locate p j
  have z := size p.length
  rw [row,HiddenTile.Fir.view,RingScan.row,if_neg (by omega),image,Rec.concat,if_pos (by omega),
      raw,map p u u blank Logic.boot (by decide), (unique p _ _ j.isLt).mpr (by unfold pin;omega)]

theorem common (p : List Op) (u v : Input) (i : Int) (h : ∀j,i≠pin p j) :
    row p u i=row p v i := by
  by_cases l : i< -↑(date p.length) ∨ ↑(center p.length)<i
  · rw [outside _ _ _ l,outside _ _ _ l]
  have z := size p.length
  rw [row,row,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row,
      if_neg (by omega),if_neg (by omega),image,image,Rec.concat,Rec.concat,
      if_pos (by omega),if_pos (by omega),raw,raw,map p u v blank Logic.boot (by decide)]
  split
  · rename_i j e
    have a := range p _ _ e
    have b := (unique p _ _ a).mp e
    exact False.elim (h ⟨j,a⟩ (by unfold pin; simp only;omega))
  rfl

theorem edit (p : List Op) (u : Input) (j : Fin p.length) (a : Bool) (i : Int) :
    row p (fun k=>if k=j.val then a else u k) i=if i=pin p j then a else row p u i := by
  by_cases w : ∃k,i=pin p k
  · obtain ⟨k,rfl⟩ := w
    rw [valueAt,valueAt]
    simp [distinct,Fin.ext_iff]
  rw [if_neg (fun e=>w ⟨j,e⟩)]
  exact common _ _ _ _ (fun k e=>w ⟨k,e⟩)

end Script
end Signed

end Rule30.Grid.Revisit.Majority
