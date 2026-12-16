import Rule30.CopperLocal

/-! One prescribed reading among infinitely many local appearances
on a single legal orbit. Only the chosen appearance is attached to
a complete western medium. The date still enters the preparation. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue (limit)
open CTS (Program)
open Pulse (Word)

variable (p : Program) (j k : Nat) (u : Word)

theorem visitStrict (k W D i n : Nat) (l : i<n) :
    raw p (visit k W D i)<raw p (visit k W D n) := by
  obtain ⟨m,t⟩ := power p 0
  rw [Nat.pow_zero,Nat.mul_one] at t
  unfold raw visit
  rw [t]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos m)
  apply Nat.add_lt_add_left
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _))

def Copies (x : Row) (r : Int) (W T U : Nat) (b : Bool) :=
  Movie x r W T U ∧ Local (run x T) (port r T) W b ∧
  (Coupler.Panel (run x T) (port r T) ↔ T=U) ∧
  (b=true → ∀ n, 72+170*n≤W → Visible (run x T) (port r T) n) ∧
  (b=false → ∀ n t : Nat, t+41*n≤W → ¬hit (run x (T+t)) (port r T-41*↑n))

theorem repetitions {D : Nat} {b : Bool} (f : Reads p j k u D b) (W M n : Nat) :
    let U := visit k W D M
    let T := visit k W D n
    let x := trialRow p j k u U b
    Copies x ((Queue.panel p).tap k) W (raw p T) (raw p U) b := by
  have a := readyAt p j k u (visitReads p f W M)
  have g := a.2.2.1
  have v := a.2.2.2.1
  unfold arrival at v
  have e := returnsAbove a.2.1
  have m := chain (visitMovie p W D n e) (visitMovie p W D M e)
  refine ⟨m,seen m g v,⟨fun y => (uniquePanel y g).1,?_⟩,?_,?_⟩
  · intro h
    rw [h]
    exact g
  · intro t i l
    exact passes m g (by rw [v,t];rfl) l
  intro t i c l
  rw [run_add]
  exact waits m g (by rw [v,t];rfl) c l

def Series (W M D : Nat) (b : Bool) :=
  let U := visit k W D M
  let x := trialRow p j k u U b
  let d := arrival p k U
  Safe p j k u U b ∧
  (∀ n, Copies x ((Queue.panel p).tap k) W (raw p (visit k W D n)) (raw p U) b) ∧
  (∀ l, raw p U<l → Before x (d-41*↑l) (raw p U) (4+l) ∧
    (b=true → First x (d-41*↑l) (raw p U+(72+129*l))))

theorem series (W M A : Nat) (s : Int)
    (afterRoom : ∀ b, limit (j+3) (u++Queue.production p j b)+2≤k)
    (cost : ∀ b, Queue.cost p j b u≤A) :
    ∃ D, A≤D ∧ D<A+533*2^(k+1) ∧
      (∀ n, label p k (visit k W D n)=s%533) ∧ ∀ b, Series p j k u W M D b := by
  have e := afterRoom false
  rw [limit,List.length_append] at e
  obtain ⟨D,i,l,c,f⟩ := phasedDelay p j k u (by omega) A s
  refine ⟨D,i,l,fun n => (visitKey p k W D n).trans c,fun b => ?_⟩
  have a := readyAt p j k u (visitReads p (f b) W M)
  refine ⟨⟨a,?_,bodyRead p j k u _ b ?_,afterRead p j k u _ b (afterRoom b)⟩,
    repetitions p j k u (f b) W M,fun n z => ?_⟩
  · exact Nat.le_trans (cost b) (by unfold visit;omega)
  · rw [limit,List.length_cons];omega
  have g := a.2.2.1
  have q := clean g.1 z
  refine ⟨q,fun hb => (announce g q ?_).1⟩
  rw [a.2.2.2.1,hb]
  rfl

end Rule30.Copper
