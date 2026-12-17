import Rule30.GridFeedbackDispatch

/-!
For any program, three independently placed toggles give an exact
obstruction to an always uncomplemented carry at a late turn.
In three of the eight settings, the generated result arrives
complemented at site 3. This reverses the control of the next
write-enable bit on those same settings.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input)
open Wire (Digits)
open Wire.Head (flip)

def distant (x : Row) := x 4 || x 5

theorem number {x y z v : Row} (a : Rightmost x y 5)
    (b : Rightmost x z 4) (c : Rightmost y v 4) :
    (distant x).toNat+(distant y).toNat+(distant z).toNat+(distant v).toNat=3 := by
  have e : ∀ p q : Bool,p≠q → q= !p := by decide
  unfold distant
  rw [←b.2 5 (by decide),←c.2 5 (by decide),e _ _ a.1,e _ _ b.1,e _ _ c.1]
  exact (show ∀ p q r : Bool,(p || q).toNat+(r || !q).toNat+
    (!p || q).toNat+(!r || !q).toNat=3 by decide) _ _ _

theorem split {x y : Row} (h : Rightmost x y 2) :
    (left x).toNat+(left y).toNat=(distant x).toNat := by
  have e : ∀ p q : Bool,p≠q → q= !p := by decide
  unfold left distant
  rw [←h.2 4 (by decide),←h.2 5 (by decide),←h.2 3 (by decide),e _ _ h.1]
  exact (show ∀ d b c : Bool,(d && (b ^^ !c)).toNat+(d && (b ^^ !!c)).toNat=d.toNat
    by decide) _ _ _

theorem arrived (k : Key) (s : Input) (w : Digits) (n i : Nat) :
    Rightmost (turn k s w (n+3)) (turn k s (flip w (2*n+i)) (n+3)) (6-↑i) := by
  have h := (enters k s w n i).after 6
  have t (v : Digits) : run (turn k s v n) 6=turn k s v (n+3) := by
    rw [turn,turn,show tick (n+3)=tick n+6 by unfold tick;omega,run_add]
  rw [t,t,show -↑i+↑(6:Nat)=(6-↑i:Int) by omega] at h
  exact h

def inverted (k : Key) (s : Input) (w : Digits) (j : Nat) :=
  turn k s w j 1 ^^ turn k s w (j+1) 3

theorem inverted_eq (k : Key) (s : Input) (w : Digits) (j : Nat) :
    inverted k s w j=left (turn k s w j) := by
  rw [inverted,(runs k s w j).2.1]
  exact (show ∀ a b : Bool,(a ^^ (a ^^ b))=b by decide) _ _

/-- Comparing the two write-enable bits determines exactly
whether the carried result was complemented. -/
theorem discrepancy (k : Key) (s : Input) (w : Digits) (j : Nat) :
    let a := reuse (turn k s w (j+1))
    let b := reuse (turn k s (flip w (2*j)) (j+1))
    let c := turn k s w j 1
    ((a ^^ b) ^^ !c)=inverted k s w j := by
  dsimp only
  rw [(first_digit k s w j).2.2.2,inverted_eq]
  exact (show ∀ a b : Bool,(!(a ^^ b) ^^ !a)=b by decide) _ _

theorem three_of_eight (k : Key) (s : Input) (w : Digits) (n : Nat) :
    sumFour w (2*n+1) (fun v =>
      (inverted k s v (n+3)).toNat+(inverted k s (flip v (2*n+4)) (n+3)).toNat)=3 := by
  have e (u : Digits) :
      (inverted k s u (n+3)).toNat+(inverted k s (flip u (2*n+4)) (n+3)).toNat=
        (distant (turn k s u (n+3))).toNat := by
    rw [inverted_eq,inverted_eq]
    exact split (arrived k s u n 4)
  simp only [sumFour,e]
  exact number (arrived k s w n 1) (arrived k s w n 2)
    (arrived k s (flip w (2*n+1)) n 2)

def DispatchAt (k : Key) (s : Input) (w : Digits) (j : Nat) :=
  Chain.Dispatch (turn k s w j 1) (turn k s w (j+1))
    (turn k s (flip w (2*j)) (j+1))

theorem no_uniform (k : Key) (s : Input) (n : Nat) :
    ¬∀ w, DispatchAt k s w (n+3) := by
  intro h
  have e (w : Digits) : inverted k s w (n+3)=false := by
    have a := (h w).1
    rw [inverted,a,Bool.xor_self]
  have f := three_of_eight k s (fun _ => false) n
  simp only [sumFour,e] at f
  contradiction

end Rule30.Grid.Feedback
