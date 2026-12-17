import Rule30.BlockPalette

/-!
Packing the k possible eastern contacts as independent strip actions.
The word of contacts uses the order from the cut toward the east.
Register bits use the opposite spatial order. The common tick is the
physical Rule 30 step, expressed separately on each side of the cut.
-/
namespace Rule30.BlockCut
open Arithmetic Ruler

def eastStep (z : Nat) := z ^^^ ((z >>> 1) ||| (z >>> 2))

def advance (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => eastStep (advance z t)

def letter (z : Nat) := (z.testBit 0,z.testBit 1)
def wire (z : Nat) : Nat → List Signal
  | 0 => []
  | t+1 => letter z :: wire (eastStep z) t

def gates (x z : Nat) :=
  x ^^^ ((x <<< 1) ||| (x <<< 2) ||| ((z%2)*3) ||| ((z >>> 1)%2))

def pulse (z x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => pulse (eastStep z) (gates x z) t

def bits (x : Nat) : Tape := fun i => x.testBit i
def patch (y : Row) (j : Int) (z n : Nat) :=
  ∀ i<n, y (j+1+↑i) = z.testBit i

variable {p n z x v b t : Nat} {j a : Int} {y : Row} {L : Row → Prop}

theorem gates_sound (z x : Nat) : bits (gates x z) = act (letter z) (bits x) := by
  have zero (r : Nat) : r%2 = (r.testBit 0).toNat := by
    simp only [Nat.testBit_zero]
    have h := Nat.mod_lt r (by decide : 0<2)
    rcases show r%2=0 ∨ r%2=1 by omega with u|u <;> simp [u]
  funext i
  simp only [bits,gates,act,letter,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [zero z,zero (z >>> 1),Nat.testBit_shiftRight]
  match i with
  | 0 =>
    cases z.testBit 0 <;> cases z.testBit (0+1) <;> simp [drive,bits] <;> rfl
  | 1 =>
    cases z.testBit 0 <;> cases z.testBit (0+1) <;> simp [drive,bits,
      show (1:Nat).testBit 1=false by decide, show (3:Nat).testBit 1=true by decide]
  | i+2 =>
    have h (u : Bool) : u.toNat*3<2^(i+2) ∧ u.toNat<2^(i+2) := by
      have c := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤i+2 by omega)
      cases u <;> simp <;> omega
    simp [drive,bits,Nat.testBit_lt_two_pow (h _).1,Nat.testBit_lt_two_pow (h _).2]

theorem pulse_sound (z x p : Nat) :
    bits (pulse z x p) = scan (wire z p) (bits x) := by
  induction p generalizing z x with
  | zero => rfl
  | succ p ih =>
    rw [pulse,ih,gates_sound]
    rfl

theorem patch.step (h : patch y j z (n+2)) :
    patch (frame y 1) j (eastStep z) n := by
  intro i hi
  rw [eastStep,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    ←h i (by omega),←h (1+i) (by omega),←h (2+i) (by omega),frame,run,run]
  unfold Rule30.step localRule
  congr 2 <;> first | omega | (congr 1;omega)

theorem patch.after (h : patch y j z (n+2*t)) :
    patch (frame y t) j (advance z t) n := by
  induction t generalizing n with
  | zero => simpa [Ruler.origin,advance] using h
  | succ t ih =>
    rw [advance,Ruler.add]
    exact (ih (n:=n+2) (by rw [show n+2+2*t=n+2*(t+1) by omega];exact h)).step

theorem patch.traced (h : patch y j z (2*p)) : trace y j p = wire z p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h2 := patch.after (t:=p) (n:=2) (show patch y j z (2+2*p) by
      rw [show 2+2*p=2*(p+1) by omega];exact h)
    have d (i : Nat) (lt : i<2) : run y p (j+↑p-(-1-i)) = (advance z p).testBit i := by
      simpa only [frame,show j+1+↑i+↑p=j+↑p-(-1-i) by omega] using h2 i lt
    have e : edge y j p = letter (advance z p) := by
      unfold edge letter Cascade.frame
      simp only [← d 0 (by decide),← d 1 (by decide)]
      congr 2 <;> omega
    have walk (w r : Nat) : wire w (r+1) = wire w r ++ [letter (advance w r)] := by
      induction r generalizing w with
      | zero => rfl
      | succ r ih =>
        have a (k : Nat) : advance (eastStep w) k = advance w (k+1) := by
          induction k with
          | zero => rfl
          | succ k hk => exact congrArg eastStep hk
        rw [wire,ih,a]; rfl
    rw [trace,e,ih (fun i hi => h i (by omega)),walk]

theorem from_edge (e : Center.Edge y a)
    (u : Has y a t v n) (loc : a-2*↑t = j+1+↑b) :
    patch (frame y t) j (v <<< b) n := by
  intro i hi
  rw [Nat.testBit_shiftLeft,frame]
  by_cases h : b≤i
  · rw [decide_eq_true h,Bool.true_and,←u _ (by omega),along]
    congr 1; omega
  rw [decide_eq_false h,Bool.false_and]
  exact (e.after t).2 _ (by omega)

/-- Every contact tested in the computational certificate arises on
the same legal trajectory. -/
theorem channel (l : L y) (c : Closed L p) (s : Splice L j) (h : patch y j z n)
    (k : Nat) (lt : 2*p+2*(p*k)≤n) :
    Permits (Seen L j) (wire (advance z (p*k)) p) := by
  have a : patch y j z (2*p+2*(p*k)) := fun i hi => h i (by omega)
  rw [← (a.after (t:=p*k) (n:=2*p)).traced]
  exact s.reuse c (c.after l k)

theorem blank_wire (l : L empty) (c : Closed L p) (h : Splice L j) :
    Permits (Seen L j) (wire 0 p) := by
  have a : patch empty j 0 (2*p) := by intro i _; simp [empty]
  rw [← a.traced]
  exact h.reuse c l

end Rule30.BlockCut
