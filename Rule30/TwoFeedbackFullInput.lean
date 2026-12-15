import Rule30.TwoFeedbackCausal

/-!
One uniform finite-patch encoding for two arbitrary natural inputs.
The registered variant permits a separate choice of the initial bit
without modifying the left tape or the placement of the detector.
-/
namespace Rule30.Two.Feedback.Full
open Wall Packet Recurrent Recurrent.Line

def padding (x h : Nat) := Pad.chooseDelay (letters x h)

def extent (x h : Nat) := distance x h (padding x h)

def raw (x h : Nat) (b : Bool) := Feedback.seed (line x h (padding x h)) b

theorem compiled (x h : Nat) (b : Bool) : Ready (raw x h b) x h b (padding x h) :=
  ⟨start _ _,Pad.clears _,Pad.residue _⟩

def row (w : List Bool) :=
  let (x,h,b) := args w
  board (raw x h b) x h (padding x h)

def sizeOfWord (w : List Bool) := extent (args w).1 (args w).2.1

def encoding := patch Parity.period (fun w => -66*↑(sizeOfWord w))
  (fun w => 72*sizeOfWord w+102) row

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  apply patched
  · intro i hi
    let k := sizeOfWord w
    let j := (-66*(k:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have p : ∀ n : Fin Parity.period.bits.length,
          Parity.period.bits.get n=decide (n.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j Parity.period.positive⟩
    let x := (args w).1
    let h := (args w).2.1
    let b := (args w).2.2
    change i< -66*k at hi
    change Parity.period.read j=Feedback.seed (line x h (padding x h)) b (i-6*k)
    have p : Pad.Fixed (line x h (padding x h)) k := by
      have f := Pad.finite (letters x h) (padding x h)
      rw [size] at f
      exact f
    rw [e,Feedback.seed,if_pos (by omega),p _ (by omega),stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change Feedback.seed _ _ (i-6*↑(sizeOfWord w))=false
    rw [Feedback.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x h : Nat) (b : Bool) :
    encoding.row (input x h b)=board (raw x h b) x h (padding x h) := by
  rw [encoding_row,row,args_input]

theorem pulse (x h : Nat) (b : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x h b)) t) ↔
      t=13*extent x h+4 ∧ follow (amount h b) x=0 := by
  rw [launch]
  exact (compiled x h b).alarm t

theorem changed (x h : Nat) (b : Bool) (n : Nat) (l : n<x) :
    let u := encoding.row (input x h b)
    let d := padding x h
    run u (520*n+98) (site x h d n)=decide (follow (amount h b) n=0) ∧
    (detector.eventually (interrupt u x h d n) ↔ h≤x ∧ ¬detector.eventually u) := by
  rw [launch]
  exact (compiled x h b).any_pass n l

/-- The values at the Y-test instruction itself. This includes the
endpoint with a positive unconsumed high part. -/
theorem Ready.operands {r : Row} {x h d : Nat} {b : Bool} (a : Ready r x h b d) :
    run r 1 (-18)=decide (0<h) ∧ run r 1 74=b := by
  have p : ((word (packet b)).testBit 73 ^^
      ((word (packet b)).testBit 74 || (word (packet b)).testBit 75))=b := by
    cases b <;> decide
  refine ⟨?_,?_⟩
  · obtain ⟨q,y,g,j⟩ : ∃ q y, Routing.Op.LeftEq r (Line.control q y) ∧
        (evolve (opcode q) 1).testBit 0=decide (0<h) := by
      cases x with
      | zero =>
        cases h with
        | zero => exact ⟨code true,Line.clock d stripe,a.legal.base,rfl⟩
        | succ h => exact ⟨(false,false),line 0 h d,a.legal.base,
            by rw [decide_eq_true (by omega)];rfl⟩
      | succ x =>
        refine ⟨code (decide (h=0)),line x (h-1) d,a.legal.base,?_⟩
        cases h with
        | zero => rfl
        | succ h => rw [decide_eq_true (show 0<h+1 by omega),decide_eq_false (show h+1≠0 by omega)];rfl
    have v : Has r (-19) 19 (opcode q) := (Routing.Op.readied (op_safe q) g).1
    exact (((v.after (m:=17) 1 (by decide)) 0 (by decide)).symm.trans j)
  · rw [a.legal.data 73 (by decide),a.legal.data 74 (by decide),a.legal.data 75 (by decide)] at p
    exact p

end Rule30.Two.Feedback.Full
