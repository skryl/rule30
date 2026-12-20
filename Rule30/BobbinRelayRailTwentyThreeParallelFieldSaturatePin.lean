import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateVisit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One six-bit preparation isolates the two report pins. Nine ticks
after the reference, every ray farther west has the same value
for all incoming counts when the same prepared continuation is
used. The statement also applies at any fixed later visit that all
the inputs can reach.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def Phase (s : Tape) := ∀k<6,s k=(42:Nat).testBit k
def port (i : Nat) : Nat := if i=0 then 0x38 else if i=1 then 0x3b else 0x3a
def firstNine (i : Nat) := ((head i).take 9).reverse

variable {x s t : Tape} {n i j : Nat} {c : Bool} {u v : Trace}

theorem Phase.start (a : Phase s) : Open s := ⟨a 0 (by decide),a 1 (by decide)⟩

private theorem later (e : ∀k,n≤k → s k=t k) (p q : Carry)
    {m : Nat} (h : ∀j,m≤j → j<n+2 → fill p s j=fill q t j) :
    ∀k,m≤k → fill p s k=fill q t k := by
  intro k hk
  by_cases l : n+2≤k
  · rw [fillWindow l e,fillWindow l (fun _ _ => rfl)]
  exact h k hk (by omega)

private theorem equalAfter (a : Phase s) (p q : Carry) (b : ∀k,n≤k → fillTrace u s k=fillTrace v s k)
    (l : n+2≤7) {m : Nat}
    (d : ∀r : Fin 2,∀k : Fin 7,m≤k.val → k.val<n+2 →
      (Repeat.manyBits (p::u) (42+64*r.val)).testBit k.val=(Repeat.manyBits (q::v) (42+64*r.val)).testBit k.val) :
    ∀k,m≤k → fillTrace (p::u) s k=fillTrace (q::v) s k := by
  apply later b p q
  intro k hm hn
  change fillTrace (p::u) s k=fillTrace (q::v) s k
  have g : ∃r : Fin 2,∀j<7,s j=(42+64*r.val).testBit j := by
    cases z : s 6
    · refine ⟨0,?_⟩
      intro j hj
      by_cases t : j<6
      · exact a j t
      rw [show j=6 by omega,z]
      rfl
    · refine ⟨1,?_⟩
      intro j hj
      by_cases t : j<6
      · exact (a j t).trans ((by decide : ∀j : Fin 6, (42:Nat).testBit j.val=(106:Nat).testBit j.val) ⟨j,t⟩)
      rw [show j=6 by omega,z]
      rfl
  obtain ⟨r,l'⟩ := g
  rw [fillLocalMany l' _ k (by omega),fillLocalMany l' _ k (by omega),
    Repeat.many_ok,Repeat.many_ok]
  exact d r ⟨k,by omega⟩ hm hn

private theorem zeroCase (a : Phase s) : ∀k,2≤k →
    fillTrace (firstNine 0) s k=fillTrace (firstNine 2) s k := by
  have b : ∀k,0≤k → fillTrace [cold,hot] s k=fillTrace [cold,hot] s k := fun _ _ => rfl
  have d := equalAfter a warm cold b (by decide) (m:=1) (by decide +kernel)
  have e := equalAfter a hot hot d (by decide) (m:=3) (by decide +kernel)
  have f := equalAfter a hot warm e (by decide) (m:=3) (by decide +kernel)
  have g := equalAfter a hot hot f (by decide) (m:=5) (by decide +kernel)
  have h := equalAfter a warm hot g (by decide) (m:=3) (by decide +kernel)
  have l := equalAfter a hot cold h (by decide) (m:=2) (by decide +kernel)
  exact equalAfter a warm warm l (by decide) (m:=2) (by decide +kernel)

theorem isolated (i : Nat) (a : Phase s) (k : Nat) (l : 2≤k) :
    fillTrace (firstNine i) s k=fillTrace (firstNine 2) s k := by
  match i with
  | 0 => exact zeroCase a _ l
  | 1 =>
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,Nat.add_comm]
    rfl
  | _+2 => rfl

def supply (s : Tape) := fillTrace (firstNine 2) s
def report (i : Nat) (s : Tape) := Rec.concat (port i).testBit 6 (drop (supply s) 6)

theorem Level.signal (h : Level x n i) (d : drop x n=s) (a : Phase s) :
    drop (steps x 9) n=report i s := by
  have e : (firstNine i).length=9 := by
    match i with
    | 0 | 1 | _+2 => rfl
  have f := Live.split (x:=x) (n:=n) (u:=firstNine i) (a:=(head i).drop 9)
    (by unfold firstNine;rw [List.reverse_reverse,List.take_append_drop];exact h.lead)
  have p := f.1
  rw [At,e] at p
  rw [Repeat.before,p,d]
  funext j
  by_cases l : j<6
  · rw [report,Rec.concat,if_pos l,fillLocalMany a _ j l,Repeat.many_ok]
    have g (i : Nat) (j : Fin 6) :
        (Repeat.manyBits (firstNine i) 42).testBit j.val=(port i).testBit j.val := by
      match i with
      | 0 | 1 => revert j;decide +kernel
      | _+2 =>
        change (Repeat.manyBits (firstNine 2) 42).testBit j.val=(port 2).testBit j.val
        revert j
        decide +kernel
    exact g i ⟨j,l⟩
  rw [isolated i a j (by omega),report,Rec.concat,if_neg l,drop,
    Nat.add_sub_of_le (by omega : 6≤j)]
  rfl

theorem chosen (hn : 2≤n) (h : Running x n i c) (d : drop x n=install (reserve j s))
    (a : Phase s) (l : j≤i) :
    drop (steps x (213+12*j)) (n+292)=report (i-j) s := by
  obtain ⟨p,q,_⟩ := visits hn h d (reserveOpen _ a.start) l
  rw [reserve,Repeat.packed] at q
  rw [show 213+12*j=204+12*j+9 by omega,steps_add]
  exact p.signal q a

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
