import Rule30.BobbinLogicTailPrimeRotorFeed

/-!
A stationary receiver for a count carried by the incoming pulse train.
For count 135*q, check a single site every 4536 ticks. At the first
scheduled low, two other fixed sites simultaneously give q modulo four.
The supply is independent of q. Off-schedule samples are unrestricted.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

variable {x : Tape} {n i k m q : Nat}

theorem farther (d : drop x n=stock) (h : Distance x n i) (s : Nat) :
    Distance x (n+14*s) i := by
  rw [←repeat_length]
  apply Thirty.through (s:=stock) (List.replicate s 0) h
  rw [h.stock d wind,repeat_stock]

theorem Waiting.more (h : Waiting x n i) : Waiting x (n+224) (i+12) := by
  have z : Distance x (n+224) i := farther h.field h.pulses 16
  obtain ⟨p,r⟩ := transfer h.ready
  refine ⟨?_,?_,?_⟩
  · rw [Rec.split,h.field]; exact shifted 16
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from p,show trace _ _ _=_ from z,Nat.add_comm i,append_train]
  · rw [Nat.mul_add,steps_add];exact r

theorem Waiting.laps (h : Waiting x n i) (j : Nat) :
    Waiting x (n+224*j) (i+12*j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact ih.more

private theorem idle (d : drop x n=stock) (h : Distance x n (k+1)) :
    steps x (12*k+8) (n+4)=true := by
  have z := h.split.1.stock d wind
  have u := h.split.2.future
  have t : trace (steps (steps x (12*k)) 8) n 8=(digits "20021220").reverse :=
    (Live.split (u:=(digits "20021220").reverse) (a:=digits "1220") u).1
  rw [steps_add]
  change drop (steps (steps x (12*k)) 8) n 4=true
  rw [Repeat.before,t,z]
  decide +kernel

private theorem early (h : Waiting x n (135*q)) (hm : m<q) :
    steps x (1508+4536*m) (n+(70+4536*m+872))=true := by
  let j := 81*m/4
  let s := 4*(81*m%4)+67
  have z := h.laps j
  have v := farther z.field z.pulses s
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le
    (show 125+378*m+1≤135*q+12*j by unfold j; omega)
  rw [e] at v
  have d : drop x (n+224*j+14*s)=stock := by rw [Rec.split,z.field,shifted]
  rw [show 1508+4536*m=12*(125+378*m)+8 by omega,
    show n+(70+4536*m+872)=n+224*j+14*s+4 by unfold j s;omega]
  exact idle d v.split.1

private theorem due (h : Waiting x n (135*q)) (a : Fin 4) :
    steps x (1508+4536*q) (n+(70+4536*q+ray a.castSucc))=
      (4*(q%4)).testBit a.val := by
  have e := active h.ready (5+324*q) a.castSucc
  have l : ∀z : Fin 4,z.castSucc≠(4:Fin 5) := by decide +kernel
  rw [←steps_add,date,if_neg (l a),bit,if_neg (l a),
    show value (5+324*q)=4*(q%4) by unfold value;omega,
    show 12*(135*q)+(1463+9*(5+324*q))=1508+4536*q by omega,
    show 14*(5+324*q)=70+4536*q by omega] at e
  exact e

theorem post (hn : 2≤n) (h : Running x n (135*q) false)
    (d : drop x n=entrance) (hm : m≤q) :
    Rule30.run (row x) (18776+4536*m) (-9690-(n:Int))=decide (m<q) := by
  have r := feed hn h d
  have g : steps (steps x 17268) (1508+4536*m) (n+27524+(70+4536*m+872))=
      decide (m<q) := by
    rcases Nat.lt_or_eq_of_le hm with l|l
    · rw [decide_eq_true l]
      exact early r l
    subst m
    have z : ∀a : Fin 4,(4*a.val).testBit 0=false := by decide +kernel
    rw [decide_eq_false (Nat.lt_irrefl q),←z ⟨q%4,by omega⟩]
    exact due r 0
  rw [←steps_add,←run_eq] at g
  unfold atTime Cascade.frame at g
  rw [show 18776+4536*m=17268+(1508+4536*m) by omega,
      show -9690-(n:Int)=0+↑(17268+(1508+4536*m):Nat)-
        ↑(n+27524+(70+4536*m+872):Nat) by omega]
  exact g

theorem report (hn : 2≤n) (h : Running x n (135*q) false)
    (d : drop x n=entrance) (a : Fin 4) :
    Rule30.run (row x) (18776+4536*q) (-8818-(n:Int)-↑(ray a.castSucc))=
      (4*(q%4)).testBit a.val := by
  have g := due (feed hn h d) a
  rw [←steps_add,←run_eq] at g
  unfold atTime Cascade.frame at g
  rw [show 18776+4536*q=17268+(1508+4536*q) by omega,
      show -8818-(n:Int)-↑(ray a.castSucc)=0+↑(17268+(1508+4536*q):Nat)-
        ↑(n+27524+(70+4536*q+ray a.castSucc):Nat) by omega]
  exact g

/-- At the first scheduled low, q modulo four in ordinary binary. -/
theorem residue (hn : 2≤n) (h : Running x n (135*q) false)
    (d : drop x n=entrance) :
    Rule30.run (row x) (18776+4536*q) (-9396-(n:Int))=(q%4).testBit 0 ∧
    Rule30.run (row x) (18776+4536*q) (-8823-(n:Int))=(q%4).testBit 1 := by
  have z : ∀a : Fin 4,(4*a.val).testBit 2=a.val.testBit 0 ∧
      (4*a.val).testBit 3=a.val.testBit 1 := by decide +kernel
  have w := z ⟨q%4,by omega⟩
  rw [show -9396-(n:Int)=-8818-(n:Int)-578 by omega,
      show -8823-(n:Int)=-8818-(n:Int)-5 by omega]
  exact ⟨(report hn h d 2).trans w.1,(report hn h d 3).trans w.2⟩

/-- A dedicated raw bit for divisibility by four, 62 ticks earlier. -/
theorem multiple (hn : 2≤n) (h : Running x n (135*q) false)
    (d : drop x n=entrance) :
    Rule30.run (row x) (18714+4536*q) (-9184-(n:Int))=decide (q%4=0) := by
  have g := active (feed hn h d).ready (5+324*q) 4
  rw [←steps_add,←steps_add,←run_eq,bit,if_pos rfl,
    show decide (value (5+324*q)=0)=decide (q%4=0) by
      have l : value (5+324*q)=0 ↔ q%4=0 := by unfold value;omega
      simp only [l]] at g
  unfold atTime Cascade.frame at g
  rw [show 18714+4536*q=17268+(12*(135*q)+(1401+9*(5+324*q))) by omega,
    show -9184-(n:Int)=0+↑(17268+(12*(135*q)+(1401+9*(5+324*q))):Nat)-
      ↑(n+27524+(14*(5+324*q)+304):Nat) by omega]
  exact g

end Field.Pair.Prime.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
