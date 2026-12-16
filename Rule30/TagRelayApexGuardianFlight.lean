import Rule30.TagRelayApexGuardian

/-! One Rule 30 trajectory with arbitrarily interleaved full clears,
first-one clears and intact deliveries. The sender sees no fault input. -/
namespace Rule30.TagRelay.Apex.Guardian
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Siren (position)
open Rule30.Packet (Has)
open Fixed (tone)

abbrev Faults := Nat → Mode
def atTick (e : Faults) (t : Nat) :=
  if t%visit=2066 then e (t/visit) else .pass
def trial (x : Row) (e : Faults) : Nat → Row
  | 0 => x
  | t+1 => clear (atTick e (t+1)) (Rule30.step (trial x e t))

def origin (x : Row) (e : Faults) (n : Nat) := trial x e (visit*n)
def generated (x : Row) (e : Faults) (n : Nat) :=
  Rule30.step (trial x e (visit*n+2065))

variable {x : Row} {i : Nibble} {n t : Nat}

theorem pass (x : Row) : clear .pass x=x := by funext j;simp [clear]

theorem unedited (x : Row) (t : Nat) : trial x (fun _ => .pass) t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [trial,ih,atTick,pass,run]

theorem off (e : Faults) (n : Nat) (h : t≤visit) (p : t≠2066) :
    atTick e (visit*n+t)=.pass := by
  rw [atTick,Nat.mul_add_mod,if_neg]
  unfold visit at *;omega

theorem before (x : Row) (e : Faults) (n : Nat) (l : t<2066) :
    trial x e (visit*n+t)=run (origin x e n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,trial,show visit*n+t+1=visit*n+(t+1) by omega,
      off e n (by unfold visit;omega) (by omega),pass,ih (by omega)]
    rfl

theorem produced (x : Row) (e : Faults) (n : Nat) :
    generated x e n=run (origin x e n) 2066 := by
  rw [generated,before x e n (by decide)]
  rfl

theorem cleared (x : Row) (e : Faults) (n : Nat) :
    trial x e (visit*n+2066)=clear (e n) (generated x e n) := by
  rw [show visit*n+2066=visit*n+2065+1 by omega,trial]
  have p : atTick e (visit*n+2065+1)=e n := by
    rw [show visit*n+2065+1=visit*n+2066 by omega,atTick,Nat.mul_add_mod,
      if_pos (by decide)]
    congr 1
    unfold visit;omega
  rw [p]
  rfl

theorem after (x : Row) (e : Faults) (n : Nat) (l : t≤15056) :
    trial x e (visit*n+(2066+t))=
      run (clear (e n) (run (origin x e n) 2066)) t := by
  induction t with
  | zero => rw [Nat.add_zero,run,cleared,produced]
  | succ t ih =>
    rw [show visit*n+(2066+t.succ)=visit*n+(2066+t)+1 by omega,trial,
      show visit*n+(2066+t)+1=visit*n+(2066+t.succ) by omega,
      off e n (by unfold visit;omega) (by omega),pass,ih (by omega)]
    rfl

theorem boundary (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (n : Nat) :
    Prepared (origin x e n) (position i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [origin,Nat.mul_succ,show visit*n+visit=visit*n+(2066+15056) by unfold visit;omega,
      after x e n (Nat.le_refl _),Siren.next]
    exact returned ih (Siren.Source.invariant h n).label _

theorem emission (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (n : Nat) :
    Has (generated x e n) (-877) 4 (if position i n=5 then 6 else 0) := by
  rw [produced]
  simpa only [(codes _ .pass (Siren.Source.invariant h n).label).1] using
    Siren.packet (f:=Land.finish) (k:=spins) (launch (boundary g h e n))

def packet (i : Nibble) (a : Mode) :=
  if i=5 then (if a=.blank then 0 else if a=.nick then 4 else 6) else 0

theorem received (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (n : Nat) :
    Has (trial x e (visit*n+2066)) (-877) 4 (packet (position i n) (e n)) := by
  rw [cleared]
  intro j l
  have a := (emission g h e n j l).symm
  rw [clear,a,packet]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    cases e n <;> by_cases p : position i n=5 <;> simp [p] <;> decide

def profile (i : Nibble) (a : Mode) (t : Nat) :=
  if arriving i a=5 ∧ decide (a=.nick)=true then Loss.missed t else tone (arriving i a) t

private theorem path (g : Prepared x i) (h : i∈Siren.labels) (a : Mode) (l : t≤14095) :
    (if t<2066 then run x t else run (clear a (run x 2066)) (t-2066)) sensor=profile i a t := by
  have b : t≤2161+9*distance spins := l
  have z := launch g
  have c := (codes _ a h).1
  have d := Beacon.hears (r:=reader) (y:=Land.supply (carry spins tape)) z (far spins) b
  by_cases u : i=5
  · subst i
    cases a
    · rw [pass,←run_add]
      split
      · exact d
      rw [show 2066+(t-2066)=t by omega]
      exact d
    · rw [nick]
      exact Loss.sample (y:=Land.supply (carry spins tape)) z (far spins) b
    rw [blank]
    have w := Loss.Blank.observe (r:=reader) (y:=Land.supply (carry spins tape)) z (far spins) b
    have r : profile 5 .blank t=Fixed.baseline t := by
      rw [profile,show arriving 5 .blank=6 by decide,if_neg (by simp),tone,if_neg (by simp)]
    rw [r]
    exact w
  have p : code i≠5 := fun v => u (c.mp v)
  have r : profile i a t=tone (code i) t := by simp [profile,arriving,u,p]
  rw [unchanged g a p,←run_add,r]
  split
  · exact d
  rw [show 2066+(t-2066)=t by omega]
  exact d

theorem column (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (n : Nat)
    (l : t≤14095) : trial x e (visit*n+t) sensor=profile (position i n) (e n) t := by
  rw [←path (boundary g h e n) (Siren.Source.invariant h n).label (e n) l]
  split
  · rw [before _ _ _ (by omega)]
  rw [←after x e n (by omega),show 2066+(t-2066)=t by omega]

end Rule30.TagRelay.Apex.Guardian
