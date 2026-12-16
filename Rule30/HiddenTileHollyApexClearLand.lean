import Rule30.HiddenTileHollyApexClearCode
import Rule30.RecurrentWrite

/-! A single clear at tick 36 of Lift changes only output phase 5.
Neither the incoming state nor the continuation is read externally.
The comparison experiment always writes the fixed value false. -/
namespace Rule30.TagRelay.Apex.Repeater.Clear
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Restart (under rewind)

def erase (x : Row) (q : Int) : Row := fun j => if j=q then false else x j
def rest (y : Row) := Direct.install 407 0 0 tail y
def port (x : Row) := view (run x 36) (-577)

private theorem splice (f : Nat → Nat) (t n d : Nat) (z : Nat → Bool) :
    rewind f t (n+d) z=rewind f t n (rewind f (t+n) d z) := by
  induction n generalizing t with
  | zero => simp [rewind]
  | succ n ih =>
    rw [Nat.succ_add,rewind,rewind,show t+n.succ=t+1+n by omega,ih]

private theorem later (c : Nat) (t n d : Nat) (z : Nat → Bool) :
    rewind (fun j => c >>> (2*j)) (t+n) d z=
      rewind (fun j => (c >>> (2*t)) >>> (2*j)) n d z := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [rewind,rewind,show t+n+1=t+(n+1) by omega,ih,Nat.mul_add,Nat.shiftRight_add]

private theorem split (y : Row) (j : Int) (_l : j<0) :
    Lift.supply y j=Direct.install 36 613 Lift.patch Lift.edges (rest y) j := by
  rw [Lift.supply,Direct.install,Direct.install]
  split
  · rw [under,under]
    change rewind _ 0 (36+407) _ _=_
    rw [splice]
    have a (r : Nat) : view (rest y) (↑(613:Nat)-↑(36:Nat))
        (↑(36:Nat)-↑(613:Nat)-↑r-1)=rewind (fun u => tail >>> (2*u)) 0 407
          (fun v => view y (↑(613:Nat)-↑(443:Nat))
            (↑(443:Nat)-↑(613:Nat)-↑v-1)) r := by
      rw [view,rest,Direct.install,if_pos (by omega),under]
      apply congr <;> first | omega | apply congrArg
      · funext v
        rw [view,view]
        congr 1
        omega
    rw [funext a,show 0+36=36+0 by omega,later]
    rfl
  rfl

variable {x y : Row} {i : Nibble}

theorem located (g : Four.Store x (Lift.supply y) i) :
    Stored (port x) (rest y) (width i) (pivot i) := by
  obtain ⟨u,_,a,b⟩ := (checked i).1
  have h : Stored x (Direct.install 36 613 Lift.patch Lift.edges (rest y))
      (Four.span i) (Four.shell i) :=
    ⟨fun j l => (g.base j l).trans (split y j l),g.word⟩
  exact Direct.transmit (t:=36) (w:=613) (z:=Lift.patch) (c:=Lift.edges)
    (width:=Four.span i) (input:=Four.shell i) (extent:=width i) (output:=pivot i) h a b

theorem sample (g : Four.Store x (Lift.supply y) i) :
    run x 36 5=charged i := ((located g).word 582 (checked i).1.choose_spec.1).symm

theorem landed (g : Four.Store x (Lift.supply y) i) :
    Ready (view (run (erase (run x 36) 5) 407) (-170)) y (silence (Lift.arrive i)) := by
  by_cases b : charged i=true
  · have w := located g
    obtain ⟨c,a,d⟩ := (checked i).2 b
    have z : Stored (Recurrent.toggle (port x) (0+↑(582:Nat))) (rest y) (width i) (cut i) := by
      refine ⟨fun j l => ?_,Recurrent.changed w.word 582⟩
      rw [Recurrent.toggle,if_neg (by omega),w.base _ l]
    have eq : Plan.Packed.join 1 0 0 (cut i)=cut i := by simp [Plan.Packed.join]
    rw [←eq] at a d
    rw [←Nat.zero_add (width i)] at d
    have r := Direct.transmit (t:=407) (w:=0) (z:=0) (c:=tail)
      (width:=width i) (input:=cut i) (extent:=span (silence (Lift.arrive i)))
      (output:=code (silence (Lift.arrive i))) z a d
    have e : Recurrent.toggle (port x) (0+↑(582:Nat))=view (erase (run x 36) 5) (-577) := by
      funext j
      rw [Recurrent.toggle,port,view,view,erase]
      by_cases p : j=582
      · subst j
        change (!run x 36 5)=false
        simp [sample g,b]
      rw [if_neg (by omega),if_neg (by omega)]
    have k : view (run (Recurrent.toggle (port x) (0+↑(582:Nat))) 407)
        (↑(407:Nat)-↑(0:Nat))=view (run (erase (run x 36) 5) 407) (-170) := by
      funext j
      rw [e,Fir.view_run,view,view,view]
      congr 1;omega
    rwa [k] at r
  have e : erase (run x 36) 5=run x 36 := by
    funext j
    rw [erase]
    split
    · subst j
      rw [sample g]
      exact (Bool.eq_false_iff.mpr b).symm
    rfl
  rw [e,←run_add,unchanged i b]
  exact Lift.landed g

end Rule30.TagRelay.Apex.Repeater.Clear
