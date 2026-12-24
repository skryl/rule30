import Rule30.CouplerStripeSwitchTowerPeriod

/-! Every active switch launches disjoint four-command controllers
at all strictly higher ranks. Their launch times and addresses
are obtained by a single finite search per rank. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (Agree)
open Quartet (Engine)

structure Live (x : Row) (i : Int) : Prop where
  clock : Root x i
  place : 0≤i
  seed : Agree (-2) x background

def pos (x : Row) (i : Int) (n : Nat) := (site x i n).pos
def ready (x : Row) (i : Int) (n : Nat) := (site x i n).time+span n+1

theorem inputs (a b : Lane) : Agree (-2) (entries a b) background := by
  intro i l
  rw [entries,if_pos (by omega)]

theorem occupied {a b : Lane} {n : Nat} (h : Empty a b n) (o : Occupied a b n) :
    Live (entries a b) (mark a n) :=
  ⟨comparison h o,by unfold mark offset;split <;> omega,inputs _ _⟩

theorem left (n : Nat) : Live (compare 0 n) 57 :=
  ⟨near n,by decide,inputs _ _⟩

theorem right (n : Nat) : Live (slow n) (offset n+237) :=
  ⟨far n,by unfold offset;omega,inputs _ _⟩

theorem remainder {n : Nat} (p : 0<n) : span n%6=2 ∨ span n%6=4 := by
  cases n with
  | zero => omega
  | succ n =>
    have z := Quartet.power n
    rw [span,Nat.pow_succ]
    omega

variable {x : Row} {i : Int} {n : Nat}

theorem Live.engine (h : Live x i) (l : 0<n) :
    Engine x (ready x i n) (pos x i n) (span n) := by
  obtain ⟨a,b,_,_⟩ := h.clock.atRank n
  have v := Quartet.start a.guard a.flip
  have z := remainder l
  exact ⟨v,z,v.complete z,fun _ => v.period z,least v h.seed (by have f:=h.place;unfold pos;omega)⟩

theorem Live.wider (h : Live x i) (l : 0<n) : pos x i n+10≤pos x i (n+1) :=
  (h.engine l).separate (h.engine (by omega)) (position x i n)

theorem Live.large (h : Live x i) (k : Int) (p : Nat) :
    ∃n,0<n ∧ k<pos x i n ∧ p<span n ∧ Engine x (ready x i n) (pos x i n) (span n) := by
  let n := k.toNat+p+1
  have l : 0<n := by unfold n;omega
  have a := (h.clock.atRank n).2.1
  have b := Nat.lt_two_pow_self (n:=n)
  refine ⟨n,l,?_,?_,h.engine l⟩
  · have r := h.place
    change k<(site x i n).pos
    unfold n at *
    omega
  unfold span
  unfold n at *
  omega

end Rule30.WriteChain.Switch.Tower
