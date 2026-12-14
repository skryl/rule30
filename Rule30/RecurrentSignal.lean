import Rule30.RecurrentNand

/-!
A bit moves through an infinite line of physical NOT gates. At any
gate, changing just its input or just its output reverses every
subsequent command on the line. The complete legal interface also
returns after either change.
-/
namespace Rule30.Recurrent.Line

/-- Coordinates move right by one site per tick. The live circuit
is translated by 19 of these coordinates every 13 ticks. -/
def travel (x : Row) (k : Nat) : Row :=
  fun i => Ruler.frame x (13*k) (i-19*(k:Int))

def Live (x : Row) (c : Bool) :=
  ∃ y : Row, Ready y (phaseBit c) ∧ x = Ruler.frame y 3

def emit (x : Row) : Bool := Ruler.frame x 1 68

theorem emitted (x : Row) (c : Bool) (h : read x 68 = (true,false,c)) : emit x = !c := by
  rw [read,Prod.mk.injEq,Prod.mk.injEq] at h
  change localRule (x 68) (x 69) (x 70) = !c
  change x 68 = true ∧ x 69 = false ∧ x 70 = c at h
  rw [h.1,h.2.1,h.2.2]
  cases c <;> rfl

theorem travel_zero (x : Row) : travel x 0 = x := by
  funext i
  simp [travel,Ruler.origin]

theorem translated_right (x : Row) (t : Nat) (a i : Int) :
    Ruler.frame (fun j => x (j-a)) t i = Ruler.frame x t (i-a) := by
  unfold Ruler.frame
  rw [translate]
  congr 1
  omega

theorem travel_add (x : Row) (k n : Nat) :
    travel x (k+n) = travel (travel x k) n := by
  funext i
  unfold travel
  rw [translated_right,← Ruler.add,Nat.mul_add]
  congr 1
  omega

theorem travel_frame (x : Row) (k : Nat) :
    travel (Ruler.frame x 3) k = Ruler.frame (frame x k) 3 := by
  funext i
  unfold travel
  rw [← Ruler.add]
  unfold Ruler.frame frame
  rw [translate,← run_add]
  congr 1 <;> omega

variable {x : Row} {c : Bool}

theorem Live.inputs (h : Live x c) : read x 68 = (true,false,c) := by
  obtain ⟨y,r,rfl⟩ := h
  exact r.read.trans (phaseBit_values _)

theorem Live.result (h : Live x c) : emit x = !c := emitted _ _ h.inputs

theorem Live.next (h : Live x c) : Live (travel x 4) (!c) := by
  obtain ⟨y,r,rfl⟩ := h
  have e : advance (phaseBit c) 4 = phaseBit (!c) := by cases c <;> rfl
  exact ⟨frame y 4,e ▸ r.after 4,travel_frame _ _⟩

def alternate (c : Bool) (k : Nat) := c ^^ decide (k%2 = 1)

theorem Live.line (h : Live x c) (k : Nat) : Live (travel x (4*k)) (alternate c k) := by
  obtain ⟨y,r,rfl⟩ := h
  have e : advance (phaseBit c) (4*k) = phaseBit (alternate c k) := by
    unfold alternate
    by_cases odd : k%2=1
    · rw [decide_eq_true odd]
      cases c <;> apply Fin.ext <;> simp [advance,phaseBit] <;> omega
    · rw [decide_eq_false odd]
      cases c <;> apply Fin.ext <;> simp [advance,phaseBit] <;> omega
  exact ⟨frame y _,e ▸ r.after (4*k),travel_frame _ _⟩

theorem Live.period (h : Live x c) (k : Nat) : Live (travel x (8*k)) c := by
  have e := h.line (2*k)
  rwa [show 4*(2*k) = 8*k by omega,show alternate c (2*k) = c by
    unfold alternate; rw [decide_eq_false (by omega),Bool.xor_false]] at e

/-- On a comparison row, alter the third input at this visit or the
actual output one tick later. The result is at the output tick. -/
def intervention (x : Row) (op : Bool) : Row :=
  if op then Ruler.frame (toggle x 70) 1 else toggle (Ruler.frame x 1) 68

def later (x : Row) (op : Bool) (k : Nat) : Row :=
  fun i => Ruler.frame (intervention x op) (13*k-1) (i-19*(k:Int))

theorem compared (y : Row) (op : Bool) :
    intervention (Ruler.frame y 3) op = fun i => probe op y (i+4) := by
  funext i
  cases op
  · simp only [intervention,if_neg (by decide : ¬false=true),← Ruler.add,probe,toggle]
    split <;> split <;> first | rfl | omega
  · change step (toggle (Ruler.frame y 3) 70) (i+1) = step (toggle (run y 3) 73) (i+4)
    have same (j : Int) :
        toggle (Ruler.frame y 3) 70 j = toggle (run y 3) 73 (j+3) := by
      simp only [toggle]
      split <;> split <;> first | rfl | omega
    simp only [step,same]
    congr 2 <;> omega

theorem position (y : Row) (op : Bool) (k : Nat) (p : 0 < k) (i : Int) :
    later (Ruler.frame y 3) op k i =
      run (probe op y) (13*k-1) (i+3-6*(k:Int)) := by
  rw [later,compared,Ruler.frame]
  have e (z : Row) (t : Nat) (j : Int) :
      run (fun a => z (a+4)) t j = run z t (j+4) := by
    simpa only [show ∀ n : Int, n - -4 = n+4 by intro n;omega] using translate z t (-4) j
  rw [e]
  congr 1
  omega

theorem Live.all_later (h : Live x c) (op : Bool) (k : Nat) (p : 0 < k) :
    read (later x op (4*k)) 68 = (true,false,!(alternate c k)) := by
  obtain ⟨y,r,rfl⟩ := h
  have q := written r op (4*k-1)
  rw [show 4*k-1+1=4*k by omega,
      show 12+13*(4*k-1) = 13*(4*k)-1 by omega,
      show (65:Int)-6*↑(4*k-1:Nat) = 71-6*↑(4*k:Nat) by omega] at q
  have u : advance (phaseBit (!c)) (4*k) = phaseBit (!(alternate c k)) := by
    unfold alternate
    by_cases odd : k%2=1
    · rw [decide_eq_true odd]
      cases c <;> apply Fin.ext <;> simp [advance,phaseBit] <;> omega
    · rw [decide_eq_false odd]
      cases c <;> apply Fin.ext <;> simp [advance,phaseBit] <;> omega
  rw [u,phaseBit_values] at q
  rw [← q]
  simp only [read,position y op (4*k) (by omega)]
  congr 3 <;> omega

theorem Live.recovered (h : Live x c) (op : Bool) : Live (later x op 20) c := by
  obtain ⟨y,r,rfl⟩ := h
  refine ⟨_,rewrite r op,?_⟩
  funext i
  rw [position _ _ _ (by decide),Ruler.frame,translate,← run_add]
  congr 1

theorem later_intervention (x : Row) (k : Nat) (p : 0 < k) :
    travel (toggle x 70) k = later x true k := by
  funext i
  rw [later,intervention,if_pos rfl,← Ruler.add,travel,
    show 1+(13*k-1)=13*k by omega]

theorem Live.redirect (h : Live x c) (k : Nat) :
    Live (travel (toggle x 70) (32*(k+1))) (!c) := by
  have r := (h.recovered true).next.period (4*k+1)
  rw [← later_intervention _ 20 (by decide),← travel_add,← travel_add,
    show 20+(4+8*(4*k+1))=32*(k+1) by omega] at r
  exact r

end Rule30.Recurrent.Line
