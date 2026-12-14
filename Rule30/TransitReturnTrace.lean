import Rule30.TransitDyadic

/-!
The effective drive of a returning right exterior during p ticks can be
encoded by p ternary symbols. A matching trace can replace a suffix of
any length, preserving the entire subsequent action on the lower strip.
-/
namespace Rule30.Transit.ReturnTrace
open Arithmetic Time

def low (x : X) (i : Nat) := (steps x i).val 0
def high (x : X) (i : Nat) := (steps x i).val 1
def gate (x : X) (i : Nat) := low x i || high x i

def Match (p : Nat) (x y : X) :=
  ∀ i, i<p → low x i = low y i ∧ gate x i = gate y i

variable {p n : Nat} {x y z : X}

theorem Match.refl (p : Nat) (x : X) : Match p x x := fun _ _ => ⟨rfl,rfl⟩

theorem Match.trans (h : Match p x y) (q : Match p y z) : Match p x z :=
  fun i lt => ⟨(h i lt).1.trans (q i lt).1,(h i lt).2.trans (q i lt).2⟩

theorem Match.scan_eq (h : Match p x y) : scan (path x p) = scan (path y p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have e := ih (fun i lt => h i (by omega))
    have g : act (key (steps x p)) = act (key (steps y p)) := by
      funext a i
      match i with
      | 0 => exact congrArg (fun b => a 0 ^^ b) (h p (by omega)).2
      | 1 => exact congrArg (fun b => a 1 ^^ (a 0 || b)) (h p (by omega)).1
      | _+2 => rfl
    funext a
    rw [path_add,path_add,scan_append,scan_append,e]
    exact congrFun g _

theorem periodic_at (r : steps x p = x) (t : Nat) (pos : 0<p) :
    steps x t = steps x (t%p) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t<p
    · rw [Nat.mod_eq_of_lt lt]
    have e : steps x t = steps x (t-p) := by
      conv => lhs;rw [show t=p+(t-p) by omega,steps_add,r]
    rw [e,ih (t-p) (by omega),← Nat.mod_eq_sub_mod (Nat.le_of_not_gt lt)]

theorem Match.forever (h : Match p x y) (pos : 0<p) (a : steps x p=x)
    (b : steps y p=y) (t : Nat) : scan (path x t) = scan (path y t) := by
  apply Match.scan_eq
  intro i _
  have e := h (i%p) (Nat.mod_lt _ pos)
  simp only [gate,high,low,periodic_at a i pos,periodic_at b i pos] at e ⊢
  exact e

theorem step_tail (x : X) (i : Nat) : steps (tail x) i = tail (steps x i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [steps,ih,steps,next_tail]

theorem return_tail (a : steps x p=x) : steps (tail x) p=tail x := by rw [step_tail,a]

theorem gate_tail (x : X) (i : Nat) :
    low x (i+1) = (low x i ^^ gate (tail x) i) := by
  rw [gate,low,high,low,low,step_tail];rfl

theorem gate_read (x : X) (i : Nat) :
    gate x i = (low x i || low (tail x) i) := by
  rw [gate,low,low,high,step_tail];rfl

theorem Match.lift (h : Match p (tail x) (tail y)) (e : x.val 0=y.val 0)
    (a : steps x p=x) (b : steps (tail y) p=tail y) :
    Match p x y ∧ steps y p=y := by
  have eq (t : Nat) (le : t≤p) : low x t=low y t := by
    induction t with
    | zero => exact e
    | succ t ih =>
      rw [gate_tail,gate_tail,ih (by omega),(h _ le).2]
  constructor
  · intro i lt
    rw [gate_read,gate_read,eq i (by omega),(h i lt).1]
    exact ⟨rfl,rfl⟩
  apply Subtype.ext
  funext i
  cases i with
  | zero =>
    have u := (eq p (Nat.le_refl p)).symm
    rw [low,low,a,e] at u
    exact u
  | succ i =>
    rw [step_tail] at b
    exact congrArg (fun u : X => u.val i) b

/-- Encode the three effective letters, including leading zeros. -/
def code (x : X) : Nat → Nat
  | 0 => 0
  | i+1 => 3*code x i + (low x i).toNat + (gate x i).toNat

theorem code_bound (x : X) (p : Nat) : code x p < 3^p := by
  induction p with
  | zero => simp [code]
  | succ p ih =>
    rw [code,Nat.pow_succ]
    cases low x p <;> cases gate x p <;> simp <;> omega

theorem same_code (q : code x p = code y p) : Match p x y := by
  induction p with
  | zero => exact fun _ hi => by omega
  | succ p ih =>
    have decode (i j : Nat) (a b c d : Bool)
        (z : 3*i+a.toNat+(a || b).toNat=3*j+c.toNat+(c || d).toNat) :
        i=j ∧ a=c ∧ (a || b)=(c || d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> omega
    obtain ⟨v,u⟩ := decode (code x p) (code y p) (low x p) (high x p) (low y p) (high y p) q
    intro i lt
    by_cases e : i=p
    · subst i;exact u
    exact ih v i (by omega)

end Rule30.Transit.ReturnTrace
