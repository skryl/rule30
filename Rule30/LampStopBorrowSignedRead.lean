import Rule30.LampStopBorrowSigned

/-!
The direction site and result site have fixed offsets. Reading their
XOR gives the ordinary binary result. The third control stage handles
the adjusted input before it reaches the output pair.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (trim line advance process follow trimmed route partial_line)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

variable {x : Row} {j : Int} {t : Nat} {g h q : Bool} {w : List Bool} {v : List Digit}

theorem Ready.head (a : Ready x j t g h (q::w) v) :
    let u := q ^^ g
    run x (t+3) (j+2-↑t)=u ∧
    run x (t+9) (j+2-↑t)=g ∧ run x (t+9) (j+5-↑t)=(u ^^ h) := by
  obtain ⟨a,e⟩ := a
  rw [program,List.flatMap_cons,List.append_assoc] at a
  have b (n : Nat) (l : 0<n) (r : n≤4) (i : Nat) :
      (line x j (t+n) 8).getD i (false,false)=pair (key g h) (packet q) n i := by
    rw [partial_line (packet q) _ a _ l (by simpa),e,pair]
  obtain ⟨k,s,f,_⟩ := circuit g h q
  have u := (b 1 (by decide) (by decide) 2).trans k
  have p := (congrArg Prod.snd (b 4 (by decide) (by decide) 5)).trans s
  have z := (congrArg Prod.fst (b 2 (by decide) (by decide) 7)).trans f
  simp only [line,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD,
    readAt,Prod.mk.injEq] at u p z
  refine ⟨?_,?_,?_⟩
  · refine Eq.trans ?_ u.2;congr 1 <;> omega
  · refine Eq.trans ?_ p;congr 1 <;> omega
  · refine Eq.trans ?_ z;congr 1 <;> omega

theorem Ready.digit (a : Ready x j t g h w v) (i : Nat) (l : i<w.length) :
    let u := t+4*i
    run x (u+3) (j+2-↑u)=(operand g w)[i]'(by simpa) ∧
    run x (u+9) (j+2-↑u)=g ∧
    run x (u+9) (j+5-↑u)=(result h (operand g w))[i]'(by simpa) := by
  induction w generalizing i t h with
  | nil => simp at l
  | cons q w ih =>
    cases i with
    | zero => rw [Nat.mul_zero,Nat.add_zero];exact a.head
    | succ i =>
      rw [show t+4*(i+1)=t+4+4*i by omega]
      exact ih a.next i (by simpa using l)

theorem Ready.read (a : Ready x j t g h w v) (i : Nat) (l : i<w.length) :
    let u := t+4*i
    (run x (u+9) (j+5-↑u) ^^ run x (u+9) (j+2-↑u))=(output g h w)[i]'(by simpa) := by
  obtain ⟨_,b,d⟩ := a.digit i l
  dsimp only
  simp only [b,d,output,operand,List.getElem_map]

end Rule30.LampStop.Borrow.Signed
