import Rule30.TagRelayApexFeedback

/-! Uniform stationary flight and physical fault timing for any
direct command, whether or not its two arrivals merge. -/
namespace Rule30.TagRelay.Apex.Feedback.Loop
open Sustain (arriving Faults)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rule30.Packet (Has)
open HiddenTile.Fir (view)
open Guardian (Mode pass)

def atTick (L : Loop) (e : Faults) (t : Nat) :=
  if t%L.visit=2066 then e (t/L.visit) else .pass

def trial (L : Loop) (x : Row) (e : Faults) : Nat → Row
  | 0 => x
  | t+1 => Guardian.clear (L.atTick e (t+1)) (Rule30.step (trial L x e t))

def origin (L : Loop) (x : Row) (e : Faults) (n : Nat) := L.trial x e (L.visit*n)
def generated (L : Loop) (x : Row) (e : Faults) (n : Nat) :=
  Rule30.step (L.trial x e (L.visit*n+2065))

variable (L : Loop) {x : Row} {i : Nibble} {t : Nat}

theorem long : 2066<L.visit := by unfold visit period;omega

theorem unedited (x : Row) (t : Nat) : L.trial x (fun _ => .pass) t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [trial,ih,atTick,pass,run]

theorem off (e : Faults) (n : Nat) (h : t≤L.visit) (p : t≠2066) :
    L.atTick e (L.visit*n+t)=.pass := by
  rw [atTick,Nat.mul_add_mod,if_neg]
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · rw [Nat.mod_self];decide
  rwa [Nat.mod_eq_of_lt l]

theorem before (x : Row) (e : Faults) (n : Nat) (l : t<2066) :
    L.trial x e (L.visit*n+t)=run (L.origin x e n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,trial,show L.visit*n+t+1=L.visit*n+(t+1) by omega,
      L.off e n (by have := L.long;omega) (by omega),pass,ih (by omega)]
    rfl

theorem produced (x : Row) (e : Faults) (n : Nat) :
    L.generated x e n=run (L.origin x e n) 2066 := by
  rw [generated,L.before x e n (by decide)]
  rfl

theorem cleared (x : Row) (e : Faults) (n : Nat) :
    L.trial x e (L.visit*n+2066)=Guardian.clear (e n) (L.generated x e n) := by
  rw [show L.visit*n+2066=L.visit*n+2065+1 by omega,trial]
  have p : L.atTick e (L.visit*n+2065+1)=e n := by
    rw [show L.visit*n+2065+1=L.visit*n+2066 by omega,atTick,Nat.mul_add_mod,
      Nat.mod_eq_of_lt L.long,if_pos rfl,Nat.mul_add_div (by have := L.long;omega),
      Nat.div_eq_of_lt L.long,Nat.add_zero]
  rw [p]
  rfl

theorem after (x : Row) (e : Faults) (n : Nat) (l : t≤Loss.remaining L.k) :
    L.trial x e (L.visit*n+(2066+t))=
      run (Guardian.clear (e n) (run (L.origin x e n) 2066)) t := by
  induction t with
  | zero => rw [Nat.add_zero,run,cleared,produced]
  | succ t ih =>
    rw [show L.visit*n+(2066+t.succ)=L.visit*n+(2066+t)+1 by omega,trial,
      show L.visit*n+(2066+t)+1=L.visit*n+(2066+t.succ) by omega,
      L.off e n (by unfold visit;have := Loss.time L.k;omega) (by omega),
      pass,ih (by omega)]
    rfl

theorem boundary (g : L.Prepared x i) (e : Faults) (n : Nat) :
    L.Prepared (L.origin x e n) (L.state e i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have b : L.visit=2066+Loss.remaining L.k := (Loss.time L.k).symm
    have a : L.origin x e (n+1)=
        run (Guardian.clear (e n) (run (L.origin x e n) 2066)) (Loss.remaining L.k) := by
      rw [origin,Nat.mul_succ,
        show L.visit*n+L.visit=L.visit*n+(2066+Loss.remaining L.k) by omega]
      exact L.after x e n (Nat.le_refl _)
    rw [a]
    exact L.returned ih _

theorem emission (g : L.Prepared x i) (e : Faults) (n : Nat) :
    Has (L.generated x e n) (-877) 4 (if L.state e i n=5 then 6 else 0) := by
  rw [produced]
  exact Siren.packet (f:=L.finish) (k:=L.k) (L.launch (L.boundary g e n))

theorem received (g : L.Prepared x i) (e : Faults) (n : Nat) :
    Has (L.trial x e (L.visit*n+2066)) (-877) 4 (Guardian.packet (L.state e i n) (e n)) := by
  rw [cleared]
  intro j l
  have a := (L.emission g e n j l).symm
  rw [Guardian.clear,a,Guardian.packet]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    cases e n <;> by_cases p : L.state e i n=5 <;> simp [p] <;> decide

theorem message (g : L.Prepared x i) (e : Faults) (n : Nat) :
    Has (view (L.trial x e (L.visit*n+(3522+10*distance L.k))) (↑(distance L.k)-1182))
      0 38 (Apex.message (arriving (L.state e i n) (e n))) := by
  rw [show 3522+10*distance L.k=2066+(1456+10*distance L.k) by omega,
    L.after _ _ _ (by unfold Loss.remaining distance;omega)]
  exact L.incoming (L.boundary g e n) _

end Rule30.TagRelay.Apex.Feedback.Loop
