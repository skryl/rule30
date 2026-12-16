import Rule30.ForwardLoomBraidProgram

/-! Finite seed with blank exteriors. Every gate in a selected finite
program reappears indefinitely. Each pass executes all those gates at
once. The one exceptional initial register cell is independent of the
program and its exterior. -/
namespace Rule30.ForwardLoom.Braid.Shelf

def Tape.record (p : Tape) (a : Bool) (i : Nat) : Record :=
  ⟨p.keys i,p.acc a i,p.data i,false⟩

def Tape.finite (p : Tape) (a : Bool) (n : Nat) : Row := fun j =>
  if j<address n-22 then false else p.padded.row a j

structure Array (x : Row) (n : Nat) (h : Nat → Record) : Prop where
  blank : Blank x
  all : ∀i, i≤n → Slot x (address i) (h i)

variable {x : Row} {h : Nat → Record} {n i : Nat}

theorem Tape.finiteBlank (p : Tape) (a : Bool) (n : Nat) : Blank (p.finite a n) := by
  intro j l
  rw [Tape.finite,if_neg (by unfold address pos;omega)]
  exact p.padded.blank _ _ l

theorem Tape.exterior (p : Tape) (a : Bool) (n : Nat) (j : Int)
    (out : j<address n-22 ∨ 8<j) : p.finite a n j=false := by
  rcases out with z|z
  · exact if_pos z
  exact p.finiteBlank a n j z

theorem Tape.single (p : Tape) (n : Nat) (j : Int) :
    p.finite false n j≠p.finite true n j ↔ j=8 := by
  by_cases l : j<0
  · rw [Tape.finite,Tape.finite,Tape.row,Tape.row,if_pos l,if_pos l]
    simp [show j≠8 by omega]
  by_cases u : 8<j
  · rw [p.finiteBlank _ n _ u,p.finiteBlank _ n _ u]
    simp [show j≠8 by omega]
  have v : ∀b : Bool,∀k : Fin 9,
      (State.word ⟨false,true,false,b⟩).testBit k.val≠
      (State.word ⟨true,true,false,b⟩).testBit k.val ↔ k.val=8 := by decide +kernel
  have z : ¬j<address n-22 := by unfold address pos;omega
  rw [Tape.finite,Tape.finite,if_neg z,if_neg z,Tape.row,Tape.row,if_neg l,if_neg l]
  exact (v _ ⟨j.toNat,by omega⟩).trans (by change j.toNat=8 ↔ _;omega)

theorem Tape.snapshot (p : Tape) (a : Bool) (n : Nat) :
    Array (east (p.finite a n) (clock n)) n (p.record a) := by
  refine ⟨(p.finiteBlank a n).later _,?_⟩
  intro i l
  have g := (p.padded.growing a n).all i l
  rw [p.entry] at g
  apply g.same
  intro k lo _
  have v := ordered l
  unfold address pos at lo
  apply light_cone
  intro j left _
  rw [Tape.finite,if_neg (by unfold address pos;omega)]

theorem Array.repeat (g : Array x n h) (k : Nat) :
    Array (east x (span (pick n)*k)) n h := by
  refine ⟨g.blank.later _,?_⟩
  intro i l
  apply (g.all i l).same
  intro j b _
  have u := ordered l
  have w : 8-j<↑(depth (pick n)) := by unfold depth;unfold address pos at b;omega
  have e (m : Nat) : Cascade.frame x 8 (span (pick n)*m) (8-j)=x j := by
    induction m with
    | zero => simp [Cascade.frame,run];congr 1;omega
    | succ m ih =>
      rw [Nat.mul_succ,span,Cascade.prefix_period x 8 g.blank _ _ _ w]
      exact ih
  have t := e k
  rw [Cascade.frame,show 8+↑(span (pick n)*k:Nat)-(8-j)=↑(span (pick n)*k:Nat)+j by omega] at t
  exact t

theorem Array.reset (g : Array x n h) (c : Nat → Record) :
    Array (paint x c (n+1)) n c := by
  constructor
  · intro j l
    rw [outside _ _ (fun i _ => Or.inr (by unfold address pos;omega))]
    exact g.blank j l
  intro i l
  exact Slot.load (fun _ u v => inside x c (by omega : i<n+1) u v)

theorem Array.inputs (g : Array x n h) (u v : Nat → Bool) (k : Int)
    (off : ∀i≤n, k≠address i ∧ k≠address i+8) :
    paint x (fun i => (h i).inputs (u i) (v i)) (n+1) k=x k := by
  by_cases e : ∃i, i≤n ∧ address i-22≤k ∧ k≤address i+8
  · obtain ⟨i,l,r,t⟩ := e
    rw [inside _ _ (by omega : i<n+1) r t]
    exact (g.all i l).onlyInputs _ _ r t (off i l).1 (off i l).2
  apply outside
  intro i l
  have z : ¬(i≤n ∧ address i-22≤k ∧ k≤address i+8) := fun d => e ⟨i,d⟩
  omega

theorem Tape.forever (p : Tape) (a : Bool) (n k : Nat) (i : Nat) (l : i≤n) :
    let t := clock n+span (pick n)*k
    let j := ↑t+address i
    let x := p.finite a n
    run x t (j+8)=p.acc a i ∧ run x t j=p.data i ∧
      run x (t+12) (j-2)=p.acc a (i+1) := by
  have g := (p.snapshot a n).repeat k
  rw [←east_add] at g
  have e := (g.all i l).read
  rw [east,view_run,view,view,view,view,←run_add] at e
  dsimp only
  generalize clock n+span (pick n)*k=t at *
  rw [show ↑t+address i+8=↑t+(address i+8) by omega,
    show ↑t+address i-2=↑t+(address i-2) by omega]
  exact ⟨e.1,e.2.1,e.2.2.1⟩

end Rule30.ForwardLoom.Braid.Shelf
