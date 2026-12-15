import Rule30.TwoFeedbackQuadCausal

/-!
One uniform finite-patch encoding for two arbitrary natural inputs.
The registered variant permits a separate choice of the initial bit
without modifying the left tape or the placement of the detector.
-/
namespace Rule30.Two.Feedback.Quad.Station
open Wall Packet Recurrent Recurrent.Line

def padding (x h : Nat) := delay (letters x h)

def extent (x h : Nat) := distance x h (padding x h)

def startLevel (b : Bool) : Level := if b then 2 else 0

def raw (x h : Nat) (b : Bool) := Feedback.seed (tape (letters x h) (padding x h)) b

theorem compiled (x h : Nat) (b : Bool) : Live (raw x h b) x h (startLevel b) (padding x h) := by
  cases b <;> exact ⟨⟨start _ _,Or.inr rfl⟩,clears _⟩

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
    change Parity.period.read j=Feedback.seed (tape (letters x h) (padding x h)) b (i-6*k)
    have p : Pad.Fixed (tape (letters x h) (padding x h)) k := by
      have f := Quad.fixed (letters x h) (padding x h)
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
      t=13*extent x h+4 ∧ follow (amount h (startLevel b)) x=0 := by
  rw [launch]
  exact (compiled x h b).alarm t

theorem changed (x h : Nat) (b : Bool) (n : Nat) (l : n<x) :
    let u := encoding.row (input x h b)
    let d := padding x h
    run u (546*n+201) (site x h d n)=decide (follow (amount h (startLevel b)) n=0) ∧
    (detector.eventually (interrupt u x h d n) ↔ h≤x ∧ Quad.follow (amount h (startLevel b)) x=2) := by
  rw [launch]
  exact (compiled x h b).any_pass n l


/-- Each intervention exchanges the two even residues. The odd
residues never hit in either run. -/
theorem changed_iff (x h n : Nat) (l : n<x) :
    detector.eventually (interrupt (encoding.row (input x h false)) x h (padding x h) n) ↔
      h≤x ∧ (x-h)%4=2 := by
  rw [(changed x h false n l).2,count]
  change (h≤x ∧ (if x≤h then h-x else (4-(x-h)%4)%4)=2) ↔ _
  split <;> omega

end Rule30.Two.Feedback.Quad.Station
