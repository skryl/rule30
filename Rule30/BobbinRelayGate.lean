import Rule30.BobbinRelaySource

/-!
Two independently loaded raw sites generate one decisive head bit at
tick 13. Replacing that bit alone on a diagnostic copy overrides the
gate in both directions. The ordinary run needs no replacement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Gate
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Bud (check Stored)
open HiddenTile.Fir (view)
open Two.Feedback.Control.Dense (Steps)
open Recurrent (frame frame_add)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

def bits (p q : Bool) := 747322879 + p.toNat*2^18 + q.toNat*2^20
def load (x : Row) (p q : Bool) : Row := fun j =>
  if j<2550 then x j else (bits p q).testBit (j-2550).toNat
def clamp (x : Row) (b : Bool) := Hub.replace (run x 13) 2562 b
def Wired (x : Row) (o : Bool) (y : Row) :=
  Routing.Op.LeftEq (view x 2550) (Ring.setup o (Station.back o y))
def index (b : Bool) : Value := if b then 5 else 0
private def result : Bool → Bool → Nat
  | false,false => 323635314
  | false,true => 503990386
  | true,false => 1040861298
  | true,true => 396249202

private def forced (p q b : Bool) :=
  if b=(p && q) then result p q else result p q ^^^ 2^18
private def firstStep (p q : Bool) : Steps := [(30,if p=q then "33313" else "33331")]
private def path (p q b : Bool) : Steps :=
  if b then
    (if p && q then [(29,"33133"),(30,"33331"),(30,"33331"),(28,"33331")]
     else if p || q then [(27,"33331"),(28,"33331"),(28,"33331"),(28,"33331")]
     else [(30,"33331"),(30,"33313"),(30,"31333"),(28,"33331")]) ++
    [(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(29,"33133"),
     (29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331")]
  else
    (if p || q then [(29,"33133"),(29,"33331")] else [(30,"33331"),(29,"33313")]) ++
    [(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),
     (30,"33331"),(30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),
     (30,"13333"),(30,"33313"),(30,"33331")]

variable {x y : Row} {o : Bool}

theorem raw (x : Row) (p q : Bool) :
    load x p q 2568=p ∧ load x p q 2570=q := by
  rw [load,if_neg (by decide),load,if_neg (by decide)]
  cases p <;> cases q <;> decide

theorem orthogonal (x : Row) (p q a b : Bool) (j : Int) :
    load x p q j≠load x a b j ↔ (j=2568 ∧ p≠a) ∨ (j=2570 ∧ q≠b) := by
  by_cases h : j=2568
  · subst j;simp [(raw x p q).1,(raw x a b).1]
  by_cases u : j=2570
  · subst j;simp [(raw x p q).2,(raw x a b).2]
  rw [load,load]
  simp only [h,u,false_and,or_self,ne_eq,iff_false]
  intro bad; apply bad
  split
  · rfl
  have z : ∀ p q,(bits p q)<2^30 := by decide +kernel
  by_cases l : (j-2550).toNat<30
  · have e : ∀ r : Fin 30,r.val≠18 → r.val≠20 →
        (bits p q).testBit r.val=(bits a b).testBit r.val := by
      cases p <;> cases q <;> cases a <;> cases b <;> decide +kernel
    exact e ⟨_,l⟩ (by simp;omega) (by simp;omega)
  have d (a b : Bool) : (bits a b).testBit (j-2550).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (z a b) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [d,d]

private theorem initialCheck (p q : Bool) :
    check 30 (result p q) [431285] (firstStep p q) 30 (bits p q)=true := by
  cases p <;> cases q <;> decide +kernel

private theorem finalCheck (p q b : Bool) :
    let i := Ring.code (items (index b))
    check (Four.span i) (shell i) (List.replicate 15 431285)
      (path p q b) 30 (forced p q b)=true := by
  cases p <;> cases q <;> cases b <;> decide +kernel

private theorem arrive (w : Wired x o y) (p q : Bool) :
    Stored (view (run (load x p q) 13) 2544)
      (carry 15 (Ring.finish o (Station.back o y))) 30 (result p q) := by
  have a : Stored (view (load x p q) 2550)
      (carry 1 (carry 15 (Ring.finish o (Station.back o y)))) 30 (bits p q) := by
    rw [←carry_add]
    refine ⟨?_,?_⟩
    · intro j l
      rw [view,load,if_pos (by omega)]
      exact w j l
    intro i l
    rw [view,load,if_neg (by omega),show ((2550:Int)+(0+↑i)-2550).toNat=i by omega]
  have g := route (y:=carry 15 (Ring.finish o (Station.back o y))) advanceSafe a (initialCheck p q)
  have z : frame (view (load x p q) 2550) advance.length=view (run (load x p q) 13) 2544 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,view,view,show advance.length=1 by rfl]
    congr 1 <;> omega
  rwa [z] at g

theorem contact (w : Wired x o y) (p q : Bool) : run (load x p q) 13 2562=(p && q) := by
  have a := (arrive w p q).word 18 (by decide)
  have e : (result p q).testBit 18=(p && q) := by cases p <;> cases q <;> decide
  exact a.symm.trans e

theorem actual (w : Wired x o y) (p q : Bool) :
    clamp (load x p q) (p && q)=run (load x p q) 13 := by
  funext j
  rw [clamp,Hub.replace]
  split
  · subst j;exact (contact w p q).symm
  rfl

private theorem changed (w : Wired x o y) (p q b : Bool) :
    Stored (view (clamp (load x p q) b) 2544)
      (carry 15 (Ring.finish o (Station.back o y))) 30 (forced p q b) := by
  have a := arrive w p q
  refine ⟨?_,?_⟩
  · intro j l
    rw [view,clamp,Hub.replace,if_neg (by omega)]
    exact a.base j l
  have e : ∀ i : Fin 30, (forced p q b).testBit i.val=
      if i.val=18 then b else (result p q).testBit i.val := by
    cases p <;> cases q <;> cases b <;> decide +kernel
  intro i l
  rw [e ⟨i,l⟩,a.word i l,view,view,clamp,Hub.replace]
  simp [show (2544:Int)+↑i=2562 ↔ i=18 by omega]

theorem received (w : Wired x o y) (p q b : Bool) :
    Ring.Stored (frame (view (clamp (load x p q) b) 2544) 15)
      (Ring.finish o (Station.back o y)) (items (index b)) := by
  have r : guard 431285=true := by have z:=advanceSafe;simpa [advance] using z
  have s : (List.replicate 15 431285).all guard=true := by simp [r]
  exact route (y:=Ring.finish o (Station.back o y)) s (changed w p q b) (finalCheck p q b)

theorem resume (w : Wired x o y) (p q b : Bool) :
    Packet (run (clamp (load x p q) b) 5512) y (code (o ^^ b)) := by
  have a := Ring.selected (received w p q b)
  have e : Station.next o (index b)=code (o ^^ b) := by cases o <;> cases b <;> rfl
  rw [(routed o (index b)).1] at a
  have z := emit (y:=endTape o y) (routed o (index b)).2 a
  have u := Held.step (a:=afterGate o) (y:=y) z
  rw [afterAction,e,←frame_add,←frame_add,←frame_add] at u
  have f : 15+(Ring.startSteps o+83+(28+cost (afterGate o)))=424 := by
    rw [afterCost];cases o <;> decide
  rw [f] at u
  have t : frame (view (clamp (load x p q) b) 2544) 424=
      run (clamp (load x p q) b) 5512 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,view]
    congr 1 <;> omega
  rwa [t] at u

theorem restored (w : Wired x o y) (p q : Bool) :
    Packet (run (load x p q) 5525) y (code (o ^^ (p && q))) := by
  have r := Gate.resume w p q (p && q)
  rw [actual w,←run_add] at r
  exact r

end Rule30.ForwardLoom.Bobbin.Relay.Gate
