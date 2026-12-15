import Rule30.QuickStopApertureWindow

/-! No full-rate stationary cyclic tag reader on the first 23 sites
of this armed eleven-tick oscillator. Slower sampling, a different
window and other oscillators remain open. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

variable {p : CTS.Program} {c : CTS.Config p} {j : Nat}

/-- Up to the initial length, the true source reads the initial tape
from left to right regardless of what the program appends. -/
theorem original (l : j<c.tape.length) :
    (iterateSource CTS.next c j).tape.headD false=c.tape[j] := by
  induction j generalizing c with
  | zero =>
    rw [iterateSource]
    generalize h : c.tape=w at l ⊢
    cases w with
    | nil => simp at l
    | cons b w => rfl
  | succ j ih =>
    have m : j<(CTS.next c).tape.length := by
      unfold CTS.next
      cases e : c.tape with
      | nil => simp [e] at l
      | cons b w =>
        simp [e] at l
        cases b <;> simp <;> omega
    rw [iterateSource,ih m]
    generalize h : c.tape=w at l ⊢
    cases w with
    | nil => simp at l
    | cons b w =>
      simp at l
      cases b <;> simp [CTS.next,h]
      exact List.getElem_append_left (by simp at l;omega)

/-- Test family with the payload in positions 80 through 86. -/
def input (i : Nat) : List Bool := List.ofFn fun j : Fin 166 =>
  if 80≤j.val then i.testBit (j.val-80) else false

def Matches (p : CTS.Program) (read : Nat → Nat → Bool) (i : Nat) (x : Row) :=
  Safe x 166 ∧ ∀ j<166,read j (seen x j)=
    (iterateSource CTS.next (CTS.initial p (input i)) j).tape.headD false

theorem Matches.bit {read : Nat → Nat → Bool} {x : Row} {i : Nat}
    (a : Matches p read i x) (l : j<7) :
    read (80+j) (seen x (80+j))=i.testBit j := by
  rw [a.2 _ (by omega),original (by simp only [CTS.initial,input,List.length_ofFn];omega)]
  simp only [CTS.initial,input,List.getElem_ofFn,if_pos (show 80≤80+j by omega),
    show 80+j-80=j by omega]

/-- Any clock-indexed function of these 23 sites fails on at least one
length-166 input of any cyclic tag program. No restriction on the
initial encoding or on the location of the rest of the tape is used. -/
theorem noReader (p : CTS.Program) (read : Nat → Nat → Bool) :
    ¬ ∀ i<128,∃ x,Matches p read i x := by
  intro h
  let x (i : Nat) := Classical.choose (h (i%128) (by omega))
  have v (i : Nat) : Matches p read (i%128) (x i) :=
    Classical.choose_spec (h (i%128) (by omega))
  obtain ⟨i,j,l,d,e⟩ := collision x (fun _ => 80) (fun k => ⟨Nat.le_refl _,(v k).1⟩)
  have q : i%128%2^7=j%128%2^7 := by
    apply Twenty.equal_mod
    intro k a
    have g : seen (x i) (80+k)=seen (x j) (80+k) := congrFun e ⟨k,a⟩
    exact ((v i).bit a).symm.trans ((congrArg (read (80+k)) g).trans ((v j).bit a))
  omega

theorem noCompiler (p : CTS.Program) (read : Nat → Nat → Bool) :
    ¬ ∀ w : List Bool,∃ x,Safe x w.length ∧ ∀ j<w.length,read j (seen x j)=
      (iterateSource CTS.next (CTS.initial p w) j).tape.headD false := by
  intro h
  apply noReader p read
  intro i _
  obtain ⟨x,u,v⟩ := h (input i)
  rw [show (input i).length=166 by simp only [input,List.length_ofFn]] at u v
  exact ⟨x,u,v⟩

end Rule30.Quick.Stop.Free.Port.Aperture
