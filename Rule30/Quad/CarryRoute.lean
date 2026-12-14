import Rule30.Quad.CarryRise

/-!
Successive physical addresses now correspond to successive detector
readings, with a 240-tick or 241-tick local transfer at the receiving
address. Each directed link contains the two isolated comparisons.
-/
namespace Rule30.Quad.Carry.Rise
open Compact (alarm AtRead)
open Parity (seed date)
open Parity.Choice (toggle)
open Rising (Bounded Loaded shift delay target)
open Fresh (assign)
set_option exponentiation.threshold 512

def depth (r n : Nat) := r+date n+513
def D (r n : Nat) := delay (depth r n)
def R (r n : Nat) : Int := ↑(D r n)+1
def T (r n : Nat) := date n+D r n
def factor := 2^272-1
def interval (r n : Nat) := D r (n+1)-D r n

theorem advance (r n : Nat) : D r (n+1)=target (depth r n) factor := by
  rw [D,delay,show depth r (n+1)=depth r n+272 by unfold depth date;omega,
    Nat.pow_add,target,delay,factor]
  have one : 1≤2^272 := Nat.two_pow_pos _
  rw [←show 1+(2^272-1)=2^272 by omega]
  simp only [Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_one]

theorem distance (r n : Nat) : interval r n=delay (depth r n)*factor := by
  rw [interval,advance,target,D]
  omega

theorem increasing (r n : Nat) : D r n<D r (n+1) := by
  rw [advance,D,target]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) (by unfold factor;decide))

theorem beyond (r n : Nat) : (r:Int)+↑n<R r n ∧ R r n<R r (n+1) := by
  have a := increasing r n
  have b : depth r n<D r n := Nat.lt_two_pow_self
  unfold depth date at b
  unfold R
  omega

theorem schedule (r n : Nat) : T r n+interval r n+272=T r (n+1) := by
  have h := increasing r n
  unfold T date interval
  omega

def actual (a r n : Nat) := run (seed a) (T r n) (R r n)
def trial (a r n : Nat) (p : Bool) := assign (run (seed a) (T r n)) (R r n) p

variable {a r n : Nat}

theorem answer (h : Rising.Loaded a r) (n : Nat) :
    actual a r n=sample a n 1 ∧
    (alarm.fires (shift (run (seed a) (T r n)) (D r n)) ↔ alarm.fires (sample a n)) := by
  have s := h.2.after (date n)
  have p := Rising.shifted (j:=(-25)) s (m:=depth r n) (by unfold depth;omega)
  rw [actual,T,run_add,D,R,D,sample]
  have e := p 1 (by decide)
  rw [shift,Remote.Store.view] at e
  exact ⟨e,Rising.gate p⟩

theorem receiver (h : Rising.Loaded a r) (n : Nat) (v : Bool) :
    let x := trial a r n v
    run x (interval r n+240) (R r (n+1)+2)=(!v) ∧
    run x (interval r n+241) (R r (n+1))=v := by
  have u := h.1
  have b : Bounded (sample a n) (r+date n) := h.2.after _
  have p := received (valid a n) b (by omega) (m:=depth r n)
    (by unfold depth;omega) factor v
  rw [transferred,transferred,start,←distance,←advance,
    show (↑(D r (n+1)):Int)+3=R r (n+1)+2 by unfold R;omega] at p
  rw [trial,T,run_add]
  exact p

theorem unaltered (a r n : Nat) :
    trial a r n (actual a r n)=run (seed a) (T r n) := unchanged _ _

theorem inputs (h : Rising.Loaded a r) (n : Nat) :
    run (seed a) (T r (n+1)-32) (R r (n+1)+2)=(!(actual a r n)) ∧
    run (seed a) (T r (n+1)-31) (R r (n+1))=actual a r n := by
  have p := receiver h n (actual a r n)
  have z := schedule r n
  dsimp only at p
  rw [unaltered,←run_add,←run_add,
    show T r n+(interval r n+240)=T r (n+1)-32 by omega,
    show T r n+(interval r n+241)=T r (n+1)-31 by omega] at p
  exact p

def edited (a r n d : Nat) (j : Int) :=
  run (toggle (run (seed a) (T r (n+1)-d)) (R r (n+1)+j)) d

def effect (a r n d : Nat) (j : Int) :=
  let y := edited a r n d j
  y (R r (n+1))=(!(actual a r (n+1))) ∧
    (alarm.fires (shift y (D r (n+1))) ↔ ¬alarm.fires (sample a (n+1)))

theorem change {k : Nat} {j : Int} {b : Bool}
    (h : Rising.Loaded a r) (p : Used (sample a n) k j b) (le : k≤272) (hj : 1≤j) :
    effect a r n (272-k) (j-1) := by
  have u := h.1
  have bnd : Bounded (sample a n) (r+date n) := h.2.after _
  have z := active bnd (by omega) (m:=depth r n) (by unfold depth;omega) factor p le hj
  dsimp only at z
  rw [←advance,intervene,show (↑(D r (n+1)):Int)+j=R r (n+1)+(j-1) by unfold R;omega,
    sample,←run_add (seed a) (date n) (D r (n+1)+k),
    ←run_add (seed a) (date n) (D r (n+1)+272),
    show date n+(D r (n+1)+272)=T r (n+1) by unfold T date;omega,
    show date n+(D r (n+1)+k)=T r (n+1)-(272-k) by unfold T date;omega] at z
  rw [effect,edited,←(answer h (n+1)).2]
  exact z.2

def linked (a r n : Nat) := effect a r n 31 0 ∨ effect a r n 32 2

theorem use (h : Rising.Loaded a r) (p : edge (sample a n)) : linked a r n := by
  rcases p with q|q
  · have e := change h q (by decide) (by decide)
    rw [show 272-241=31 by decide,show (1:Int)-1=0 by decide] at e
    exact Or.inl e
  have e := change h q (by decide) (by decide)
  rw [show 272-240=32 by decide,show (3:Int)-1=2 by decide] at e
  exact Or.inr e

theorem recurrent (h : Rising.Loaded a r) (n : Nat) :
    linked a r n ∨ linked a r (n+1) :=
  (consecutive a n).imp (use h) (use h)

theorem allBefore (h : Rising.Loaded a r) (n : Nat)
    (p : ∀ i<n, ¬alarm.fires (sample a i)) :
    ∀ i<n, linked a r i := fun i hi => use h (silent (p i hi))

end Rule30.Quad.Carry.Rise
