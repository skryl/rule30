import Rule30.BobbinRelayRailTwentyThreeParallelFieldPin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One-cell diagnostic. In a comparison orbit, complementing the
generated contact eighteen ticks before the seam selects the other
exact carry marker. No unread operand word changes at the seam.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def eighteen := digits "022102212002022102"
def changed (c : Bool) : Nat := if c then 0x3c62f18bc6f else 0x3c62f18bc61
def afterEdit (c : Bool) := eighteen.reverse ++ register (!c)

variable {x s : Tape} {n l i j w r : Nat} {c a b : Bool} {u v : Trace}

private theorem chunk (h : Window x n 42 w.testBit)
    (e : i+l≤42) (g : ∀t : Fin l,w.testBit (i+t.val)=r.testBit t.val) :
    Window x (n+i) l r.testBit := by
  intro t ht
  rw [Nat.add_assoc,h _ (by omega)]
  exact g ⟨t,ht⟩

private theorem start (hn : 2≤n) (h : Window x n (l+2) w.testBit)
    (g : free l (Range.pack w l) u=true) : Mark x (n+(l+2)) u := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 q] at *
  exact ⟨free_ok (Range.inside h) g⟩

private theorem transit (hn : 2≤n) (h : Window x n (l+2) w.testBit) (f : Mark x n u)
    (m : 4≤u.length) (e : examine l w [] u v=true) : Mark x (n+(l+2)) v := by
  rw [past_irrelevant m _ _ _ (trace x n 4)] at e
  exact ⟨examine_ok hn h rfl f.future e⟩

theorem altered (hn : 2≤n) (h : Window x n 42 (changed c).testBit) :
    Mark x (n+42) (afterEdit c) := by
  cases c
  · have f := start (l:=4) (w:=0x21) (u:=digits "2220") (n:=n+0) (by omega)
      (chunk (i:=0) h (by decide) (by decide +kernel)) (by decide +kernel)
    have g := transit (l:=12) (w:=0x22f1) (v:=digits "221201212201212") (by omega)
      (chunk (i:=6) h (by decide) (by decide +kernel)) f (by decide) (by decide +kernel)
    exact transit (l:=20) (w:=0x3c62f1) (v:=afterEdit false) (by omega)
      (chunk (i:=20) h (by decide) (by decide +kernel)) g (by decide) (by decide +kernel)
  · have f := start (l:=5) (w:=0x6f) (u:=digits "2020") (n:=n+0) (by omega)
      (chunk (i:=0) h (by decide) (by decide +kernel)) (by decide +kernel)
    have g := transit (l:=19) (w:=0x1e3178) (v:=digits "20122020021220002020") (by omega)
      (chunk (i:=7) h (by decide) (by decide +kernel)) f (by decide) (by decide +kernel)
    exact transit (l:=12) (w:=0x3c62) (v:=afterEdit true) (by omega)
      (chunk (i:=28) h (by decide) (by decide +kernel)) g (by decide) (by decide +kernel)

theorem patch (h : drop x n=loaded c s) :
    drop (RingScan.replace x (n+3) c) n=Rec.concat (changed c).testBit 42 (suffix s) := by
  have e (c : Bool) (i : Fin 42) :
      (if i.val=3 then c else (word c).testBit i.val)=(changed c).testBit i.val := by
    decide +revert +kernel
  funext i
  simp only [drop,RingScan.replace,Nat.add_left_cancel_iff]
  change (if i=3 then c else drop x n i)=_
  rw [h,loaded,Rec.concat,Rec.concat]
  by_cases l : i<42
  · rw [if_pos l,if_pos l]
    exact e _ ⟨i,l⟩
  simp only [if_neg l,if_neg (by omega : i≠3)]

theorem switch (hn : 2≤n) (h : drop x n=loaded c s) (z : Stable s) :
    let y := RingScan.replace x (n+3) c
    Mark (steps y 18) (n+42) (register (!c)) ∧ drop (steps y 18) (n+42)=s := by
  obtain ⟨w,d⟩ := Stage.unpack (patch h)
  have e := (altered hn w).future
  obtain ⟨t,g⟩ := Live.split (u:=eighteen) (a:=register (!c)) e
  change trace (steps _ 18) _ 18=eighteen at t
  dsimp only
  refine ⟨⟨g⟩,?_⟩
  rw [Repeat.before,t,d,suffix,←fill_append,show eighteen++six=Twin.train history [] 2 from rfl,
    cycle z]

theorem diagnostic (hn : 2≤n) (h : Mark x n (register c))
    (d : drop x n=prefixTape (record a b) s) (z : Stable s) :
    let y := RingScan.replace (steps x 426) (n+621) (Parallel.carry c a b)
    Mark (steps y 18) (n+660) (register (!Parallel.carry c a b)) ∧
      drop (steps y 18) (n+660)=s :=
  switch (by omega) (contact hn h d z).1 z

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
