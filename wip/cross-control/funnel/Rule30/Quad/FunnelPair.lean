import Rule30.Quad.FunnelWatch

/-!
Two accesses to the same independently encoded pair. The first
answer selects the second read. Replacing just the first source or
just the first record still selects the appropriate original input.
-/
namespace Rule30.Quad.Funnel.Pair
open Compact (Suffix)
open Radial (put)
open Plan.Packed

def pick (p a b : Bool) := if p then b else a
def word (p a b : Bool) :=
  199066 ^^^ (p.toNat*217157) ^^^ (a.toNat*1034) ^^^ (b.toNat*270336)
def start (p a b : Bool) := seed 1 0 (word p a b)
def gateRow (p a b : Bool) := run (start p a b) 341
def archive (p a b : Bool) := run (start p a b) 346

def substitute (w i : Nat) (b : Bool) :=
  join 1 i w (Shuttle.overwrite (w >>> i) b)

def change (w : Nat) (p d : Bool) :=
  substitute w (if p then 2 else 1) (encode p d)

def resume (w : Nat) := outbound 1 0 (Shuttle.collect 1 w)

def Good (w : Nat) (p a b : Bool) :=
  w.testBit 0=p ∧ (if p then w.testBit 2=(!b) else w.testBit 1=a)

instance (w : Nat) (p a b : Bool) : Decidable (Good w p a b) := by
  unfold Good
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem check : ∀ p a b : Bool,
    let w := word p a b
    let u := outbound 1 0 w
    let z := fold u
    w.testBit 0=p ∧ w.testBit 10=a ∧ w.testBit 13=b ∧
    Good u p a b ∧ z.testBit 1=p ∧ z.testBit 340=a ∧ z.testBit 347=b ∧
    ∀ d : Bool, Good (resume (Shuttle.overwrite z d)) d a b ∧
      Good (resume (fold (change u p d))) d a b := by decide +kernel

variable {x : Row} {j : Int} {w : Nat} {p a b : Bool}

theorem substitute_ok (s : Suffix x j w) (i : Nat) (d : Bool) :
    Suffix (put x (j+↑i) d) j (substitute w i d) := by
  have upper : Suffix x (j+↑i) (w >>> i) := by
    intro l
    rw [Nat.testBit_shiftRight,s]
    congr 1
    omega
  have z := Shuttle.replaced upper d
  apply z.prepend
  intro k hk
  rw [put,if_neg (by omega)]
  exact s k

theorem change_ok (s : Suffix x 16 w) (e : x 16=p) (d : Bool) :
    Suffix (writeSource x 15 d) 16 (change w p d) := by
  rw [writeSource,show (15:Int)+1=16 by rfl,e]
  cases p
  · exact substitute_ok s 1 d
  exact substitute_ok s 2 (!d)

structure Visit (x : Row) (p a b : Bool) : Prop where
  live : Live x 0 1 0
  selector : x 16=p
  selected : x (source 15 p)=encode p (pick p a b)
  result : Outcome x 0 1 0 (pick p a b)

theorem visit_ok (h : Armed x 0 1 0) (g : Guard x 15) (s : Suffix x 16 w)
    (e : Good w p a b) : Visit x p a b := by
  have u : x 16=p := (s 0).symm.trans e.1
  have y : x (source 15 p)=encode p (pick p a b) := by
    have l := e.2
    cases p
    · exact (s 1).symm.trans l
    exact (s 2).symm.trans l
  have z : input x 15=pick p a b := by
    rw [input,show (15:Int)+1=16 by rfl,u]
    cases p
    · exact y
    change x 18=(!b) at y
    change (!x 18)=b
    rw [y,Bool.not_not]
  have r : Outcome x 0 1 0 (input x 15) := h.outcome g
  rw [z] at r
  exact ⟨h.live g,u,y,r⟩

theorem returning (h : Cleared x 0 1 0) (s : Suffix x 15 w)
    (e : Good (resume w) p a b) :
    Visit (run x 363) p a b := by
  have u := h.reload.1
  have t := u.view (h.replay s)
  obtain ⟨r,_,g⟩ := u.access
  rw [←run_add] at t r g
  exact visit_ok r g t e

structure Initial (x : Row) (p a b : Bool) : Prop where
  fieldP : x 1=p
  fieldA : x 11=a
  fieldB : x 14=b
  first : Visit (run x 341) p a b
  old : run x 346 16=p
  savedA : run x 346 355=a
  savedB : run x 346 362=b

theorem initial (p a b : Bool) : Initial (start p a b) p a b := by
  have h : Ready (start p a b) 0 1 0 := prepared _ _ _
  have s : Suffix (start p a b) 1 (word p a b) := Funnel.initial _ _ _
  obtain ⟨u,v,y,g,k,r,t,_⟩ := check p a b
  have z : Suffix (archive p a b) 15 (stored 1 0 (word p a b)) := h.stored s
  exact ⟨(s 0).symm.trans u,(s 10).symm.trans v,(s 13).symm.trans y,
    visit_ok h.access.1 h.access.2.2 (h.view s) g,(z 1).symm.trans k,
    (z 340).symm.trans r,(z 347).symm.trans t⟩

theorem recordTest (p a b d : Bool) :
    Visit (run (put (archive p a b) 15 d) 363) d a b := by
  have h : Ready (start p a b) 0 1 0 := prepared _ _ _
  have s : Suffix (start p a b) 1 (word p a b) := Funnel.initial _ _ _
  obtain ⟨_,_,_,_,_,_,_,g⟩ := check p a b
  have r : Cleared (put (archive p a b) 15 d) 0 1 0 :=
    Shuttle.edit (j:=14) (i:=15) h.write.1 (by decide) d
  exact returning r (Shuttle.replaced (h.stored s) d) (g d).1

theorem sourceTest (p a b d : Bool) :
    Visit (run (writeSource (gateRow p a b) 15 d) 368) d a b := by
  have h : Ready (start p a b) 0 1 0 := prepared _ _ _
  have s : Suffix (start p a b) 1 (word p a b) := Funnel.initial _ _ _
  obtain ⟨_,_,_,_,_,_,_,g⟩ := check p a b
  have q := change_ok (h.view s) (initial p a b).first.selector d
  have r := (h.access.1.replace h.access.2.2 d).1
  have z := returning r.write.1 (folded r q) (g d).2
  rw [←run_add] at z
  exact z

theorem autonomous (p a b : Bool) :
    Visit (run (start p a b) 709) (pick p a b) a b := by
  have y := recordTest p a b (pick p a b)
  have e : put (archive p a b) 15 (pick p a b)=archive p a b := by
    funext i
    rw [put]
    split
    · subst i
      have u := (initial p a b).first.result.record
      rw [←run_add] at u
      exact u.symm
    rfl
  rw [e,archive,←run_add] at y
  exact y

end Rule30.Quad.Funnel.Pair
