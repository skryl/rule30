import Rule30.MotorEchoRead

/-! The actual last command reads one, then the same ray measures
equality of the generated count with the programmed threshold.
The measurement is the input bit of a real turn. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Ruler (frame add)
open Rotor.Front.Pair
open Signal (heard)

private theorem conserved {x y : Row} {r : Int} {t : Nat} {b : Bool} (d : Drive x y r t b)
    (u : Nat) (le : u≤t) :
    (frame x u r ^^ frame y u r)=(x r ^^ y r) := by
  induction u with
  | zero => rw [Ruler.origin,Ruler.origin]
  | succ u ih =>
    rw [add,add,Rotor.tick,Rotor.tick,d.before u (by omega) (r+1) (by omega) (by omega),
      d.before u (by omega) (r+2) (by omega) (by omega),←ih (by omega)]
    exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide) _ _ _

variable (p : Program) (n c q : Nat)

theorem last_command (lo : target q≤Compass.count p c n) :
    run (seed p n 1 (wait q) c) (820*n) (stage n 1 (wait q) n-1)=false := by
  have d := echo_drive p n c q lo
  have a := conserved d _ (Nat.le_refl _)
  have w := (write (restored p n 1 (wait q) c (by decide)) d).1
  have pulse : frame (clock n 1 (wait q)) (wait q) (port n (wait q))=false := by
    have z := clock_phase n 1 (wait q) (wait q) (-1)
    rw [show port n (wait q)+↑(1:Nat)+ -1=port n (wait q) by omega,Compass.stock,
      Compass.bit.same (j:=91) (by have := delay_time q;omega)] at z
    change frame _ _ _=Compass.bit 91 at z
    exact z.trans (show Compass.bit 91=false by decide)
  have raw : clock n 1 (wait q) (port n (wait q))=true := by
    rw [clock,show port n (wait q)-(port n (wait q)+↑(1:Nat))= -1 by omega]
    decide
  rw [w,pulse,raw] at a
  rw [show stage n 1 (wait q) n-1=port n (wait q) by
    unfold stage start port Compass.base;omega]
  change lastRow p n 1 (wait q) c (port n (wait q))=false
  simpa using a.symm

theorem command_echo (lo : target q≤Compass.count p c n) :
    let x := seed p n 1 (wait q) c
    let u := 820*n+wait q
    let j := port n (wait q)+↑(wait q)
    run x (820*n) (port n (wait q))=false ∧
    run x u j=true ∧ run x u (j+1)=false ∧
    run x u (j+2)=decide (target q<Compass.count p c n) ∧
    run x (u+1) (j+1)=result p c n q := by
  have d := echo_drive p n c q lo
  have w := write (restored p n 1 (wait q) c (by decide)) d
  have z := last_command p n c q lo
  rw [show stage n 1 (wait q) n-1=port n (wait q) by
    unfold stage start port Compass.base;omega] at z
  dsimp only
  rw [run_add _ (820*n) (wait q),Nat.add_assoc,run_add _ (820*n) (wait q+1),
    show port n (wait q)+↑(wait q)+1=port n (wait q)+1+↑(wait q) by omega,
    show port n (wait q)+↑(wait q)+2=port n (wait q)+2+↑(wait q) by omega]
  refine ⟨z,w.1,d.side,d.input.trans ?_,?_⟩
  · by_cases h : Compass.count p c n=target q
    · rw [result,decide_eq_true h,decide_eq_false (by omega)];rfl
    rw [result,decide_eq_false h,decide_eq_true (by omega)];rfl
  rw [show port n (wait q)+1+↑(wait q)=port n (wait q)+↑(wait q+1:Nat) by omega]
  exact w.2.1

theorem answer (lo : target q≤Compass.count p c n) :
    heard (seed p n 1 (wait q) c) ↔ Compass.count p c n=target q := by
  rw [signal p n 1 (wait q) c (by decide) (echo_drive p n c q lo),result,decide_eq_true_eq]

theorem echo_input (s : List Bool) (lo : target q≤Compass.count (tail s) c s.length) :
    heard (machine.row (encode (tail s) s.length 1 (wait q) c)) ↔
      Compass.count (tail s) c s.length=target q := by
  rw [encoded,answer _ _ _ _ lo]

theorem direction (lo : target q≤Compass.count p c n) :
    let x := seed p n 1 (wait q) c
    let u := 820*n+(wait q+1)
    let j := head (port n (wait q)) (wait q)
    Armed (run x u) j (result p c n q) ∧
    run x (u+11) (j+27)=result p c n q := by
  have h := armed (restored p n 1 (wait q) c (by decide)) (echo_drive p n c q lo)
  dsimp only
  rw [run_add _ (820*n+(wait q+1)) 11,run_add _ (820*n) (wait q+1)]
  exact ⟨h,decision h⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
