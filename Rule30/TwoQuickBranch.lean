import Rule30.TwoQuickSignal

/-!
Physical register comparisons on the two orbits from the Y decision.
The bonus interval is a live loop on the fast path and a dormant
interval on the slow path. Every possible late parity debit still
controls the final report.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

theorem Forward.steps {r : Row} {w : Stock} {n : Nat} {v : Bool}
    (a : Forward r w n v) {i : Nat} (l : i≤n) :
    Forward (run r (480*i)) w (n-i) v := by
  induction i with
  | zero => exact a
  | succ i ih =>
    have h := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega] at h
    rw [show 480*(i+1)=480*i+480 by omega,run_add]
    exact h.next.2

def forward (x y : Nat) (e : Bool) (i : Nat) := run (entry x y e) (480*i)
def credited (y i : Nat) (v : Bool) := y-1+i+(2*i+1)*(!v).toNat

theorem transfer (x y i : Nat) (e : Bool) (l : i≤x) :
    View ⟨.transfer (mode y e),x-i,credited y i (mode y e)⟩ (forward x y e i) ∧
    forward x y e i 7=mode y e ∧ forward x y e i 9=mode y e ∧
    run (forward x y e i) 11 0=decide (i=x) := by
  have a := (opening x y e).2.steps l
  have v := View.down a
  have z : current (stock x y) (x-i) (mode y e)=credited y i (mode y e) := by
    rw [current,total]
    cases mode y e <;> simp [gain,credited] <;> omega
  rw [down,z] at v
  simp only [show i=x ↔ x-i=0 by omega]
  exact ⟨v,a.test⟩

theorem disparity (y i : Nat) :
    let a := credited y i (mode y false)
    let b := credited y i (mode y true)
    a=b+(2*i+1) ∨ b=a+(2*i+1) := by
  cases y <;> simp [credited,mode]

def bonusRow (x y : Nat) (e : Bool) (i : Nat) :=
  run (forward x y e x) (240+(480*(stock x y).base+720*i))

theorem Back.bonusStep {r : Row} {w : Stock} {v : Bool} {e : Nat}
    (a : Back r w 0 (e+1) v) : Back (run r 720) w 0 e v := by
  have h := a.ready
  have l := a.bonus
  rw [ret,plain,loans] at h
  exact ⟨a.base,by omega,h.triple.2⟩

theorem bonus (x y i : Nat) (e : Bool) (l : i≤2*x+1) :
    Back (bonusRow x y e i) (stock x y) 0 (2*x+1-i) (mode y e) := by
  induction i with
  | zero =>
    have s := (opening x y e).2.steps (Nat.le_refl x)
    rw [Nat.sub_self] at s
    have a := s.cross.2.ready
    rw [ret] at a
    rw [bonusRow,Nat.mul_zero,Nat.add_zero,run_add]
    exact ⟨Nat.zero_le _,Nat.le_refl _,a.plain.2⟩
  | succ i ih =>
    have q := ih (by omega)
    rw [show 2*x+1-i=2*x+1-(i+1)+1 by omega] at q
    rw [bonusRow,show 240+(480*(stock x y).base+720*(i+1))=
      240+(480*(stock x y).base+720*i)+720 by omega,run_add]
    exact q.bonusStep

theorem compare (x y i : Nat) (e : Bool) (l : i<2*x+1) :
    testY (bonusRow x y e i)=mode y e := by
  rw [(bonus x y i e (by omega)).test.2.2]
  cases mode y e <;> simp [amount] <;> omega

theorem disagrees (x y i : Nat) (l : i<2*x+1) :
    testY (bonusRow x y false i)≠testY (bonusRow x y true i) := by
  rw [compare _ _ _ _ l,compare _ _ _ _ l]
  simp [mode]

theorem Ready.inverts {r : Row} {p : Bool} {n : Nat} (a : Ready (countdown (n+1)) p r) :
    watch.eventually (cut r true) ↔ ¬watch.eventually r := by
  have q := a
  rw [countdown] at q
  obtain ⟨s,f⟩ := Ready.edit (a:=true) q true
  rw [Bool.xor_true,Bool.xor_true,Bool.not_not] at f
  rw [←after_quiet s]
  simp only [Detector.eventually,a.pulse,f.pulse,exists_eq_left,odd_succ]
  cases p <;> cases odd n <;> decide

theorem late (x y i : Nat) (e : Bool) (l : i<(stock x y).base) :
    let t := lead x y-60+240*i
    let r := run (changed x y e) t
    View ⟨.last ((!(mode y e)) ^^ odd i),(stock x y).base-i,0⟩ r ∧
      (watch.eventually (cut r true) ↔ ¬watch.eventually (changed x y e)) := by
  obtain ⟨s,a⟩ := common x y e
  rw [show (stock x y).base=i+((stock x y).base-i) by omega] at a
  obtain ⟨g,h⟩ := Ready.final (m:=i) (n:=(stock x y).base-i) a
  rw [←run_add] at h
  refine ⟨.last h,?_⟩
  rw [show (stock x y).base-i=((stock x y).base-i-1)+1 by omega] at h
  exact h.inverts.trans (not_congr (after_quiet (s.add g)))

end Rule30.Two.Quick
