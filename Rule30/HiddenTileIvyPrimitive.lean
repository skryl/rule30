import Rule30.HiddenTileIvyClock

/-! Any eventual period of the station, for any program, must
be divisible by 194945. A multiple of an alleged period would
transport a compulsory comparison into a quiet subinterval. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Feed Strike)

def Cyclic (r : Nat → Row) (n p : Nat) := ∀t,n≤t → r (t+p) 0=r t 0

variable {r : Nat → Row} {x : Row} {b : Nat → Slot} {p n k d j : Nat} {f : Feed} {i : Slot}

theorem Cyclic.many (g : Cyclic r n p) (k : Nat) : Cyclic r n (k*p) := by
  induction k with
  | zero => intro t _;rw [Nat.zero_mul,Nat.add_zero]
  | succ k ih =>
    intro t h
    rw [Nat.succ_mul,←Nat.add_assoc,g _ (by omega),ih _ h]

theorem Signals.primitive (g : Signals r b) (a : ∀t,n≤t → (jump r (t+p) ↔ jump r t)) :
    period ∣ p := by
  have jumpEq (m t : Nat) (l : n≤t) : jump r (t+m*p) ↔ jump r t := by
    induction m with
    | zero => rw [Nat.zero_mul,Nat.add_zero]
    | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,a _ (by omega),ih]
  have quiet (q u : Nat) (l : 164<u) (s : u≤152899) : ¬jump r (anchor q+u) := by
    rw [g.jumpAt q u s]
    unfold pulseAt
    omega
  have gap (d : Nat) (l : 0<d) (s : d≤97472) :
      ∃m,164<5+m*d ∧ 5+m*d≤152899 := by
    by_cases h : d<160
    · exact ⟨160,by omega,by omega⟩
    exact ⟨1,by rw [Nat.one_mul];omega,by rw [Nat.one_mul];omega⟩
  let q := p/period
  let u := p%period
  have z : p=period*q+u := (Nat.div_add_mod p period).symm
  by_cases e : u=0
  · exact ⟨q,by rw [e,Nat.add_zero] at z;exact z⟩
  have l : u<period := Nat.mod_lt _ (by decide)
  by_cases c : u≤97472
  · obtain ⟨m,h,w⟩ := gap u (by omega) c
    have eq : anchor n+5+m*p=anchor (n+m*q)+(5+m*u) := by
      have d := congrArg (m*·) z
      dsimp only at d
      rw [Nat.mul_add,Nat.mul_left_comm m] at d
      unfold anchor
      rw [Nat.mul_add period n]
      omega
    have v := (jumpEq m (anchor n+5) (by unfold anchor period;omega)).mpr (g.tickFive _)
    rw [eq] at v
    exact False.elim (quiet _ _ h w v)
  obtain ⟨m,h,w⟩ := gap (period-u) (by omega) (by unfold period;omega)
  have eq : anchor n+(5+m*(period-u))+m*p=anchor (n+m*(q+1))+5 := by
    have d := congrArg (m*·) (show p+(period-u)=period*(q+1) by rw [Nat.mul_succ];omega)
    dsimp only at d
    rw [Nat.mul_add,Nat.mul_left_comm m] at d
    unfold anchor
    rw [Nat.mul_add period n]
    omega
  have v := (jumpEq m (anchor n+(5+m*(period-u))) (by unfold anchor period;omega))
  rw [eq] at v
  exact False.elim (quiet _ _ h w (v.mp (g.tickFive _)))

theorem Ready.primitive (g : Ready x f i) (a : Cyclic (run x) n p) : period ∣ p := by
  apply (Aligned.signals g).primitive (n:=n)
  intro t l
  simp only [jump,trace,show t+p+101=t+101+p by omega,a _ l,a (t+101) (by omega)]

theorem Ready.editedPrimitive (g : Ready x f i) (e : occupied x k) (v : Strike d j)
    (a : Cyclic (veto x k d j) n p) : period ∣ p := by
  apply (Aligned.revised g (k:=k) e v).primitive (n:=n)
  intro t l
  simp only [jump,editedTrace,show t+p+101=t+101+p by omega,a _ l,a (t+101) (by omega)]

end Rule30.HiddenTile.Ivy
