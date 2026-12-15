import Rule30.TwoSixValveMuxScout

/-!
Build a skewed phase reference from an ordinary simultaneous
raw key, one target tap at a time. The new phase comes from
the same target stream via a delay register. Its acquisition
finishes before discovery of the final three sentinel taps.
-/
namespace Rule30.Two.Six.Valve.Mux.Boot
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def Raw (s : Board) (w : Tape) (i a : Nat) := ∀ j<i, Pipe.input s a j=w j

variable {s : Board} {x : Channels} {r w : Tape} {a b t n i j : Nat}

theorem preserve (h : Calibrated s) (l : j<i) (a k : Nat) :
    Pipe.input s (a+2^i*k) j=Pipe.input s a j := by
  have g := h.rays.right i a k (h.rays.earlier l)
  rw [Nat.one_mul] at g
  exact g

theorem flip (h : Calibrated s) (a i : Nat) :
    Pipe.input s (a+2^i) i≠Pipe.input s a i := by
  have g := (h.rays.shift i a).1
  rw [Nat.one_mul] at g
  exact g

theorem exact_raw (h : Calibrated s) (g : Raw s w i a) (k : Nat) :
    Raw s w i (a+k) ↔ 2^i ∣ k := by
  induction i with
  | zero => exact ⟨fun _ => Nat.one_dvd _,fun _ _ l => False.elim ((Nat.not_lt_zero _) l)⟩
  | succ i ih =>
    constructor
    · intro u
      obtain ⟨v,rfl⟩ := (ih (fun j l => g j (by omega))).mp (fun j l => u j (by omega))
      have e := (u i (by omega)).trans (g i (by omega)).symm
      rcases Nat.mod_two_eq_zero_or_one v with m|m
      · obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero m
        exact ⟨d,by rw [Nat.pow_succ,Nat.mul_assoc]⟩
      have t : a+2^i*v=(a+2^i)+2^(i+1)*(v/2) := by
        conv => lhs;rhs;rhs;rw [show v=1+2*(v/2) by omega]
        rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc,←Nat.add_assoc]
      rw [t,preserve h (Nat.lt_succ_self _)] at e
      exact False.elim (flip h a i e)
    rintro ⟨d,rfl⟩ j l
    rw [preserve h l,g j l]

def gate (x : Channels) (w r : Tape) (i t : Nat) :=
  routed (fun k => x (t+k)) r (fun k => x (t+k) i == w i) i

def update (x : Channels) (r : Tape) (i t n : Nat) : Tape :=
  fun j => if j=i then Pipe.shift (fun k => x k i) t (pad i) n else r j

def First (y : Tape) (n : Nat) := y n=true ∧ ∀ k<n, y k=false

/-- Each level enters on the tick after the previous acceptance. -/
inductive Built (x : Channels) (w : Tape) (b : Nat) : Nat → Nat → Tape → Prop where
  | start : Built x w b 0 b (fun _ => false)
  | more {i t n : Nat} {r : Tape} :
      Built x w b i t r → First (gate x w r i t) n →
      Built x w b (i+1) (t+n+1) (update x r i t n)

def Known (s : Board) (x : Channels) (i : Nat) :=
  ∀ t j, j<i → x t j=Pipe.input s t j

theorem gate_iff (h : Calibrated s) (f : Known s x (i+1))
    (g : Locked s r i a) (l : a≤t) (k : Nat) :
    gate x w r i t (k+i)=true ↔
      Pipe.input s (t+k) i=w i ∧ 2^i ∣ t+k-a := by
  rw [gate,mapped (y:=physical s t) (fun _ _ e => f _ _ (by omega)),
    output h g l,beq_iff_eq,f _ i (by omega)]

theorem soon (h : Calibrated s) (f : Known s x (i+1)) (g : Locked s r i a) (w : Tape) :
    ∃ d, d≤2^(i+1) ∧ gate x w r i (a+i) d=true := by
  have p := Nat.lt_two_pow_self (n:=i)
  have c := flip h (a+2^i) i
  rw [show a+2^i+2^i=a+2^(i+1) by rw [Nat.pow_succ];omega] at c
  by_cases e : Pipe.input s (a+2^i) i=w i
  · refine ⟨2^i,by rw [Nat.pow_succ];omega,?_⟩
    rw [←Nat.sub_add_cancel (Nat.le_of_lt p),gate_iff h f g (by omega),
      show a+i+(2^i-i)=a+2^i by omega,Nat.add_sub_cancel_left]
    exact ⟨e,Nat.dvd_refl _⟩
  have d : Pipe.input s (a+2^(i+1)) i=w i :=
    (show ∀ x y z : Bool, x≠y → y≠z → x=z by decide) _ _ _ c e
  refine ⟨2^(i+1),Nat.le_refl _,?_⟩
  have u : i≤2^(i+1) := by rw [Nat.pow_succ];omega
  rw [←Nat.sub_add_cancel u,gate_iff h f g (by omega),
    show a+i+(2^(i+1)-i)=a+2^(i+1) by omega,Nat.add_sub_cancel_left]
  exact ⟨d,Nat.pow_dvd_pow _ (by omega)⟩

theorem First.bound {y : Tape} (f : First y n) {d : Nat} (p : y d=true) : n≤d := by
  by_cases l : d<n
  · exact False.elim (Bool.noConfusion (p.symm.trans (f.2 _ l)))
  omega

theorem kept (h : Calibrated s) (f : Known s x (i+1)) (g : Locked s r i a)
    (q : Raw s w i a) (e : First (gate x w r i (a+i)) n) :
    Locked s (update x r i (a+i) n) (i+1) (a+n) ∧ Raw s w (i+1) (a+n) := by
  have l : i≤n := by
    by_cases z : n<i
    · exact False.elim (Bool.noConfusion (e.1.symm.trans (before z)))
    omega
  have y := e.1
  rw [←Nat.sub_add_cancel l,gate_iff h f g (by omega),
    show a+i+(n-i)=a+n by omega,Nat.add_sub_cancel_left] at y
  have m := (aligned h g n).mpr y.2
  have u := (exact_raw h q n).mpr y.2
  constructor
  · intro j k
    rw [update]
    by_cases b : j=i
    · subst j
      rw [if_pos rfl]
      have z := fits i
      have v := Pipe.passes (fun k => x k i) (a+i) (pad i) (n-pad i)
      rw [Nat.sub_add_cancel (by unfold pad;omega)] at v
      rw [v,f _ _ (by omega),phase,show a+i+(n-pad i)=a+n+slot i by unfold pad;omega]
    rw [if_neg b]
    exact m _ (by omega)
  intro j k
  by_cases b : j=i
  · subst j;exact y.1
  exact u _ (by omega)

end Rule30.Two.Six.Valve.Mux.Boot
