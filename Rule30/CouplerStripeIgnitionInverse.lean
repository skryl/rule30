import Rule30.CouplerStripeIgnitionBranch

/-! A ten-cell test on the reversible word gives an exact
backward stopping condition. After the first inverse gate is
passed, no later forward tick can imitate it. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def stop (w : Word) := decide (packed w 0 10=0xf1 ∨ packed w 0 10=0x171)

private theorem previous {w : Word} (p : normal w) (g : stop (tick w)=true) :
    stop w=true := by
  have h := running w 1
  have e : Stripe.Gate (step (seed w)) stripe (2*↑(place w 1)+1) := by
    refine ⟨alternating,low _,fun i l => h.1 i (by omega),?_⟩
    have a := bits h 0 10
    rw [Int.natCast_zero,Int.add_zero] at a
    rw [show step (seed w)=run (seed w) 1 by rfl,a]
    unfold Stripe.Form
    exact of_decide_eq_true g
  have z := e.prev
  have c : (2:Int)*↑(place w 1)+1-4=1 := by
    have b : (2:Int)*↑(place w 1)+1-4>0 :=
      Int.lt_of_not_ge fun l => z.first.2 ((started w).1 _ (by omega))
    rcases (started w).first p with a|a <;>
      by_cases k : (2:Int)*↑(place w 1)+1-4=1
    · exact k
    · exact False.elim (a (z.2.2.1 _ (by omega)))
    · exact k
    exact False.elim (a (z.2.2.1 _ (by omega)))
  have m := z.2.2.2
  rw [c,firstTen] at m
  exact decide_eq_true m

private theorem off : ∀v : Mode,∀d q : Bool,(d || q)=true →
    stop (tick (source v d q))=false := by decide +kernel

private theorem nonzero {v : Mode} {d q : Bool} (h : (d || q)=true) (n : Nat) :
    stop (evolve (source v d q) (n+1))=false := by
  induction n with
  | zero => exact off v d q h
  | succ n ih =>
    rw [evolve]
    cases e : stop (tick (evolve (source v d q) (n+1))) with
    | false => rfl
    | true =>
      have p : normal (source v d q) := (ancestor v d q h).1
      exact False.elim (Bool.false_ne_true (ih.symm.trans (previous (p.always _) e)))

def scan : Word → Nat → Option (Nat × Word)
  | w,0 => if stop w then some (0,w) else none
  | w,k+1 => if stop w then some (0,w) else
      (scan (back w) k).map (fun u => (u.1+1,u.2))

theorem scanExact {v : Mode} {d q : Bool} (h : (d || q)=true) (t k : Nat) :
    let y := source v d q
    scan (evolve y t) k=if t≤k then some (t,y) else none := by
  have p : normal (source v d q) := (ancestor v d q h).1
  have a : stop (source v d q)=true := decide_eq_true (ancestor v d q h).2.1
  dsimp only
  induction t generalizing k with
  | zero => cases k <;> simp [evolve,scan,a]
  | succ t ih =>
    cases k with
    | zero => rw [scan,nonzero h,if_neg (by decide),if_neg (by omega)]
    | succ k =>
      rw [scan,nonzero h,if_neg (by decide),evolve,backNext (p.always _),ih]
      by_cases l : t≤k
      · rw [if_pos l,if_pos (by omega)]
        rfl
      · rw [if_neg l,if_neg (by omega)]
        rfl

end Rule30.WriteChain.Ignition
