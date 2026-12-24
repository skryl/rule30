import Rule30.CouplerStripeSpliceCount

/-! The earlier physical row is recoverable at every later age.
The last high moves one cell per tick, so the inverse uses two blanks. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {a : Int}

theorem inverse (h : Ended x a) : Stripe.prev (step x) Stripe.blank (a+2)=x := by
  let y := Stripe.prev (step x) Stripe.blank (a+2)
  have e (j : Int) (l : a<j) : y j=x j := by
    rw [h.2 _ l]
    exact Stripe.rest (x:=step x) (z:=Stripe.blank) (b:=a+2) j (by omega)
  have p : Near (step y) (step x) (a+2-1) := one _ _ _
  funext i
  by_cases l : a<i
  · exact e _ l
  let m := (a+1-i).toNat
  have c : Match (step y) (step x) (i+1) m := fun j u v =>
    p j (by unfold m at v;omega)
  have g := Stripe.backMatch c (e _ (by unfold m;omega)) (e _ (by unfold m;omega))
  exact g _ (Int.le_refl i) (by omega)

def undo (a : Int) : Nat → Row → Row
  | 0,y => y
  | n+1,y => undo a n (Stripe.prev y Stripe.blank (a+↑n+2))

theorem restored (h : Ended x a) (n : Nat) : undo a n (run x n)=x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [undo,run,inverse (h.future n),ih]

theorem scan {v : Word} (r : Root v) (t n : Nat) :
    Ignition.scan (evolve v t) n=if t≤n then some (t,v) else none := by
  have g : Ignition.stop v=true := by
    rw [Ignition.stop,←firstTen]
    exact decide_eq_true r.2.2.1.2.2.2
  have q (u : Nat) : Ignition.stop (evolve v (u+1))=false := by
    cases a : Ignition.stop (evolve v (u+1)) with
    | false => rfl
    | true =>
      exfalso
      have h := running v (u+1)
      refine r.noGate (Nat.succ_pos u) (a:=2*↑(place v (u+1))+1)
        ⟨alternating,low _,fun i l => h.1 i (by omega),?_⟩
      have c := Ignition.bits h 0 10
      rw [Int.natCast_zero,Int.add_zero] at c
      rw [c]
      unfold Stripe.Form
      exact of_decide_eq_true a
  induction t generalizing n with
  | zero => cases n <;> simp [Ignition.scan,evolve,g]
  | succ t ih =>
    cases n with
    | zero => rw [Ignition.scan,q,if_neg (by decide),if_neg (by omega)]
    | succ n =>
      rw [Ignition.scan,q,if_neg (by decide),evolve,backNext (r.1.always _),ih]
      by_cases c : t≤n
      · rw [if_pos c,if_pos (by omega)];rfl
      rw [if_neg c,if_neg (by omega)];rfl

end Rule30.WriteChain.Splice
