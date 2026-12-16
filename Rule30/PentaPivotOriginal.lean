import Rule30.PentaPivotTrace

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}

def original (b : Bool) : Word := [b,false,true,false,false,true]

theorem replaces (s : Digit) (b : Bool) : eval (original b) s=Five.act b s := by
  decide +revert +kernel

def expand (w : Word) : Word := w.flatMap original
theorem length (w : Word) : (expand w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (original b++expand w).length=_
    rw [List.length_append,List.length_cons,ih,show (original b).length=6 by rfl]
    omega

theorem execute (w : Word) (s : Digit) : eval (expand w) s=Five.eval w s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    change eval (original b++expand w) s=_
    rw [compose,replaces,ih,Five.eval]

theorem taps (h : Held x (deck b y) s) :
    run x 7 0=(!(!b && decide (s=4))) ∧
    run x 8 (-1)=(!b && decide (s=4)) := by
  obtain ⟨k,_⟩ := readied (Dense.shielded (q:=Five.code b)
    ((show ∀u : Bool,Dense.safe (Five.code u)=true by decide +kernel) b)) h.base
  have t : Has x (-19) 19 (Five.code b) := k
  have f : Has x (-19) 27 (first b (packet s)) := t.append (m:=8) (b:=packet s) h.data
  have k : ∀b : Bool,∀s : Digit,
      (evolve (first b (packet s)) 7).testBit 12=(!(!b && decide (s=4))) ∧
      (evolve (first b (packet s)) 8).testBit 10=(!b && decide (s=4)) := by decide +kernel
  exact ⟨(f.after (m:=13) 7 (by decide) 12 (by decide)).symm.trans (k b s).1,
         (f.after (m:=11) 8 (by decide) 10 (by decide)).symm.trans (k b s).2⟩

theorem read (u v : Word) (b : Bool) (s : Digit) :
    let x := seed (expand (u++b::v)) s
    let p := !b && decide (Five.eval u s=4)
    run x (312*u.length+7) (-126*↑u.length)=(!p) ∧
    run x (312*u.length+8) (-1-126*↑u.length)=p := by
  let w := expand (u++b::v)
  have eq : w=expand u++(b::[false,true,false,false,true]++expand v) := by
    unfold w expand
    rw [List.flatMap_append,List.flatMap_cons]
    rfl
  have h := setup w s
  rw [eq] at h
  have f := chain (u:=expand u) (v:=(b::[false,true,false,false,true]++expand v)) h
  rw [←eq,List.cons_append,load] at f
  obtain ⟨a,g⟩ := taps f
  rw [position,length,execute] at a g
  have l : 6*u.length+1≤w.length := by rw [eq,List.length_append,length];simp
  dsimp only
  constructor
  · rw [same l (by omega)]
    rw [show 312*u.length+7=52*(6*u.length)+7 by omega,
        show -126*(↑u.length:Int)=0-21*↑(6*u.length:Nat) by omega]
    exact a
  rw [same l (by omega)]
  rw [show 312*u.length+8=52*(6*u.length)+8 by omega,
      show (-1:Int)-126*↑u.length= -1-21*↑(6*u.length:Nat) by omega]
  exact g

end Rule30.Penta.Pivot
