import Rule30.CompassBellCrestFocusBlock

/-!
The first seven sites beyond the initial prefix have a Boolean
interpretation. The sixth site is a data bit. The other sites
control whether it arrives unaltered, negated or overridden.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
open Packet Plan.Packed

def choose (s : Nat) (d v w r q h k : Bool) :=
  if s=20 then true
  else if s=4 then !d || (!v && !w && q && (!r || h || k))
  else d && ((v && ((!r && !q) || (!w && r))) || (!v && w && ((!h && !k) || r || q)))

def data (x : Row) (b : Int) (s : Nat) :=
  choose s (x (b+6)) (x (b+7)) (x (b+8)) (x (b+9)) (x (b+10)) (x (b+11)) (x (b+12))

def decode (x : Row) (b : Int) :=
  if x (b+4) then 28 else if x (b+5) then 20 else 4

def request (x : Row) (b : Int) := data x b (decode x b)

def sweep (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => evolve (join 1 1 (clock t).toNat (sweep z t)) 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem values : ∀ v∈table 0,∀ u : Fin 128,
    (sweep (join 1 5 v.1 u.val) 10).testBit 1=
      choose v.1 (u.val.testBit 0) (u.val.testBit 1) (u.val.testBit 2)
        (u.val.testBit 3) (u.val.testBit 4) (u.val.testBit 5) (u.val.testBit 6) := by
  decide +kernel

variable {x : Row} {b : Int} {t j : Nat} {v : Nat × Nat}

theorem Start.reset (h : Start x b) (p : Quiet x b (13*j)) : Start (run x (13*j)) b := by
  obtain ⟨v,l,q,e⟩ := stateAt h p
  rw [show 13*j%13=0 by omega] at q
  exact ⟨l.phase (by omega),v,q,e⟩

theorem State.prefix (p : State x b 0 v) : Has x (b+1) 5 v.1 ∧ decode x b=v.1 := by
  have e := p.2.2
  simp only [read,bits,Prod.mk.injEq] at e
  refine ⟨?_,?_⟩
  · intro i l
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · rw [show b+1+↑(0:Nat)=b+1 by omega,e.1]
    · rw [show b+1+↑(1:Nat)=b+2 by omega,e.2.1]
    · rw [show b+1+↑(2:Nat)=b+3 by omega,e.2.2.1]
    · rw [show b+1+↑(3:Nat)=b+4 by omega,e.2.2.2.1]
    rw [show b+1+↑(4:Nat)=b+5 by omega,e.2.2.2.2]
  rw [decode,e.2.2.2.1,e.2.2.2.2]
  exact (by decide +kernel : ∀ u∈table 0,
    (if u.1.testBit 3 then 28 else if u.1.testBit 4 then 20 else 4)=u.1) _ p.2.1

private theorem bit (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j e
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

theorem packet (x : Row) (b : Int) (n : Nat) : ∃ z : Fin (2^n),Has x b n z.val := by
  induction n with
  | zero => exact ⟨⟨0,by decide⟩,fun _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨z,p⟩ := ih
    let w := join 1 n z.val (x (b+n)).toNat
    refine ⟨⟨w%2^(n+1),Nat.mod_lt _ (by exact Nat.pow_pos (by decide))⟩,?_⟩
    intro i r
    change (w%2^(n+1)).testBit i=_
    rw [Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and]
    exact (p.append (bit _ _)) _ r

theorem Start.sweeps {z : Nat} (h : Start x b) (p : Has x (b+1) 12 z) (l : t≤10) :
    Has (run x t) (b+1) (12-t) (sweep z t) := by
  induction t with
  | zero => exact p
  | succ t ih =>
    have q := h.extend (j:=0) (fun i e => by omega) (t:=t) (by omega)
    obtain ⟨_,w⟩ := stateAt h q
    have u := bit (run x t) b
    rw [w.1.current] at u
    exact (u.append (ih (by omega))).after 1 (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
