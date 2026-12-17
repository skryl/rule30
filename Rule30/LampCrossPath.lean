import Rule30.LampCrossBudget

/-!
Two consecutive writes one site apart. An intervention is the
identity or a single flip. The actual row uses the identity twice.
-/
namespace Rule30.Quick.LampCross
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

def flip (u : Row) (j : Int) (a : Bool) := if a then LampLoop.alter j u else u
def send (u : Row) (t : Nat) (a : Bool) := flip (run u t) 6 a
def receive (u : Row) (t : Nat) (a b : Bool) := flip (step (send u t a)) 7 b
def evaluate (u : Row) (t : Nat) (a b : Bool) := run (receive u t a b) (6-t)

variable {x y t : Nat}

theorem flipState (x j t : Nat) (a : Bool) :
    flip (state t x) (1+↑j) a=state t (x ^^^ (if a then 2^j else 0)) := by
  cases a
  · simp [flip]
  exact LampFifth.altered _ _ _

theorem arrival (h : Ready x) (l : t≤5) (a b : Bool) :
    receive (row x) t a b=state (t+1) (joint (sweep x t) a b) := by
  rw [receive,send,h.partial t (by omega),show (6:Int)=1+↑(5:Nat) by decide,
    flipState,one _ _ (by omega),show (7:Int)=1+↑(6:Nat) by decide,flipState,
    show clock t=true by unfold clock;exact decide_eq_true (by omega)]
  rfl

theorem result (h : Ready x) (l : t≤5) (a b : Bool) :
    evaluate (row x) t a b=state 7 (pre (sweep x t) t a b) := by
  rw [evaluate,arrival h l,LampFifth.advance _ _ _ (by omega),show t+1+(6-t)=7 by omega]
  rfl

theorem actual (u : Row) (l : t≤5) : evaluate u t false false=run u 7 := by
  change run (run u (t+1)) (6-t)=run u 7
  rw [←run_add,show t+1+(6-t)=7 by omega]

theorem output (h : Ready x) (l : t≤5) {q a b : Bool}
    (w : test (sweep x t) t q a b=true) :
    let v := evaluate (row x) t a b
    step v=row (post (sweep x t) t a b) ∧ Pace.Active (post (sweep x t) t a b) ∧
      Output v ((q ^^ a ^^ b)=true) := by
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at w
  obtain ⟨⟨k,p⟩,m⟩ := w
  have a' := LampLag.active p
  let v := evaluate (row x) t a b
  have eq : step v=row (post (sweep x t) t a b) := by
    rw [show v=state 7 (pre (sweep x t) t a b) from result h l a b,one _ _ (fun _ => k)]
    rfl
  have g : (gate true).fires v := by
    rw [show v=state 7 (pre (sweep x t) t a b) from result h l a b,gate_iff,edge]
    have z : (post (sweep x t) t a b).testBit 0=true := a'.2
    rw [post,Watched.tick_zero,localRule,k] at z
    simp at z
    exact ⟨rfl,k,z⟩
  exact ⟨eq,a',(LampTwice.output g eq a').iff (by rw [m])⟩

theorem table {q : Bool} (u : Row) (l : t≤5)
    (p : ∀ a b, Output (evaluate u t a b) ((q ^^ a ^^ b)=true)) :
    Output (run u 7) (q=true) := by
  have k := p false false
  rwa [actual u l,Bool.xor_false,Bool.xor_false] at k

/-- The sender just rose. The bit already in the receiving cell is
one, so the ordinary update there is the complement of the sender.
The receiving cell falls in the unedited run. Restoring the previous
sender alone prevents this fall. -/
theorem relay {u : Row} (p : run u t 6=true) (r : run u t 7=true) (a b : Bool) :
    send u t a 6=(!a) ∧ step (send u t a) 7=a ∧ receive u t a b 7=(a ^^ b) := by
  have s : send u t a 6=(!a) := by
    cases a <;> simp [send,flip,LampLoop.alter,p]
  have k : send u t a 7=true := by
    cases a <;> simp [send,flip,LampLoop.alter,r]
  have v : step (send u t a) 7=a := by
    rw [step,show (7:Int)-1=6 by decide,s,k]
    cases a <;> rfl
  refine ⟨s,v,?_⟩
  cases b <;> simp [receive,flip,LampLoop.alter,v]

end Rule30.Quick.LampCross
