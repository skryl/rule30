import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateRegister

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One changed contact is enough to invert the final data bit for
all four register positions, both independent data values, and
every countdown length. The ordinary execution needs no edits.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def prior (i : Nat) := ((head i).take 6).reverse
def rest := ((under.drop 6).take 6).reverse
def stop (q : Phase4) (b : Bool) := Repeat.manyBits (prior 0) (coded q b)

variable {x s : Tape} {n i j : Nat} {q : Phase4} {c b : Bool}

theorem Level.six (h : Level x n i) :
    drop (steps x 6) n=fillTrace (prior i) (drop x n) := by
  have g := Live.split (x:=x) (n:=n) (u:=prior i) (a:=(head i).drop 6)
    (by unfold prior;rw [List.reverse_reverse,List.take_append_drop];exact h.lead)
  have l : (prior i).length=6 := by match i with | 0 | 1 | _+2 => rfl
  have e := g.1
  rw [At,l] at e
  rw [Repeat.before,e]

theorem Level.contact (h : Level x n i) (a : Open (drop x n)) :
    steps x 6 (n+1)=(i==0) := by
  have g : ∀j<2,drop x n j=(2:Nat).testBit j := by
    intro j hj
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl
    · exact a.1
    exact a.2
  change drop (steps x 6) n 1=_
  rw [h.six,fillLocalMany g _ 1 (by decide),Repeat.many_ok]
  match i with
  | 0 | 1 => decide +kernel
  | i+2 =>
    rw [show (i+2==0)=false by simp,prior,head,if_neg (by omega),if_neg (by omega)]
    decide +kernel

theorem Level.intervene (hn : 2≤n) (h : Level x n 0) (a : Stores (drop x n) q b) :
    let y := RingScan.replace (steps x 6) (n+1) false
    steps y 6 (n+4)=(!(b ^^ (q.val==1))) := by
  let y := RingScan.replace (steps x 6) (n+1) false
  have p : Future (steps x 6) n rest.reverse := by
    have e : Future x n ((prior 0).reverse++(under.drop 6)) := h.mark.future
    have f : Future (steps x 6) n (under.drop 6) := (Live.split e).2
    have z := truncate (u:=under.drop 6) (v:=rest.reverse) (x:=steps x 6) (n:=n) ⟨f⟩
      ⟨(under.drop 6).drop 6,by rw [rest,List.reverse_reverse,List.take_append_drop]⟩
    exact z.future
  have e := Race.Guard.agree (y:=y) hn p
    (fun j l => by simp [y,RingScan.replace,show j≠n+1 by omega])
  rw [Future,List.reverse_reverse,show rest.reverse.length=6 by rfl] at e
  have r : Word (drop (steps x 6) n) (stop q b) := by
    intro k l
    rw [h.six,fillLocalMany a _ k l,Repeat.many_ok]
    rfl
  have f : Word (drop y n) (stop q b ^^^ 2) := by
    intro k l
    have t := r k l
    rw [drop] at t
    unfold y
    rw [drop,RingScan.replace,Nat.testBit_xor]
    by_cases v : k=1
    · rw [v,if_pos rfl]
      rw [v,h.contact a.opened] at t
      rw [←t]
      rfl
    have u : (2:Nat).testBit k=false := by
      rcases (by omega : k=0 ∨ k=2 ∨ k=3 ∨ k=4) with rfl|rfl|rfl|rfl <;> rfl
    rw [u,Bool.xor_false,if_neg (by omega),t]
  change drop (steps y 6) n 4=_
  rw [Repeat.before,e,fillLocalMany f _ 4 (by decide),Repeat.many_ok]
  have t (q : Phase4) (b : Bool) :
      (Repeat.manyBits rest (stop q b ^^^ 2)).testBit 4=(!(b ^^ (q.val==1))) := by
    decide +revert +kernel
  exact t _ _

def trial (x : Tape) (n i : Nat) :=
  Rec.trial (row x) (210+12*i) (↑(210+12*i:Nat)-↑(n+293:Nat)) false

theorem changed (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (a : Stores s q b) :
    let t := 216+12*i
    let r : Int := ↑t-↑(n+296:Nat)
    Rule30.run (trial x n i) 6 r=(!Rule30.run (row x) t r) := by
  obtain ⟨v,g⟩ := active hn h d a (Nat.le_refl _)
  rw [Nat.sub_self] at v
  have u := v.intervene (by omega) g
  dsimp only at u ⊢
  rw [←steps_add,show 204+12*i+6=210+12*i by omega] at u
  have f := Rec.placed x (n+293) (210+12*i) false (216+12*i) (n+296) (by omega)
  rw [show 216+12*i-(210+12*i)=6 by omega,Rec.edited,run_eq,run_eq] at f
  rw [write hn h d a]
  exact f.symm.trans u

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
