import Rule30.TrackPairReadPlain

/-! The three possible PairRead appointments within a calendar slot.
Each admits an approach and departure interval on ordinary Rule 30
ticks. Its entire interval, plus one more tick, lies in the same slot. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def P (p : CTS.Program) := (panel p).P
def block (p : CTS.Program) (t : Nat) := epoch (t/P p)

inductive Event (p : CTS.Program) : Nat → Nat → Nat → Prop
  | reset (z : Word) : Event p (base (panel p) z) (P p*beginAt p z) 0
  | photo (z : Word) (i : Nat) (a : Bool) (l : live p z i) :
      Event p (slot (panel p) z i) (P p*day p z i a) (i+1)

/-- Offsets count distance from the source. On the appointed tick
the lag increases by two, so the physical site steps west by one. -/
def excursion (s d t : Nat) :=
  if t<s then d-(s-1-t) else d+2-(t-s)

variable {p : CTS.Program} {s d e t i : Nat} {z : Word}

theorem wide (p : CTS.Program) : 9≤P p := Four.enough p

theorem pos (p : CTS.Program) : 0<P p := by have := wide p;omega

theorem small (r : ready p z) (i : Nat) (a : Bool) : date p z a<slot (panel p) z i := by
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 3 (short z))
  have g := (room (panel p) z).2.2
  have y := delayLimit (h:=proposal z) (v:=written p (proposal z)) r
  have b := Nat.two_pow_pos (3*(proposal z).length)
  unfold width scale at g
  rw [Nat.mul_assoc 16,Nat.add_mul,Nat.one_mul] at g
  change height (proposal z).length≤height z.length at l
  change 0<height (proposal z).length at b
  cases a <;> simp only [date,Bool.false_eq_true,if_false,if_true,slot] <;> omega

theorem square (e : Nat) : 2*e+1≤4^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ];omega

theorem margins (r : ready p z) (i : Nat) (a : Bool) :
    let e := slot (panel p) z i
    start e+2*e+1≤day p z i a ∧ day p z i a+e<start (e+1) := by
  let e := slot (panel p) z i
  have h : date p z a<e := small r i a
  have l := square e
  have g := Nat.mul_le_mul_left (4^e)
    (show 5≤(if a then 11 else 7)-date p z a%3 by split <;> omega)
  have u := Nat.mul_le_mul_left (4^e)
    (show (if a then 11 else 7)-date p z a%3≤11 by split <;> omega)
  change start e+2*e+1≤appointed e (date p z a) a ∧
    appointed e (date p z a) a+e<start (e+1)
  unfold start appointed
  rw [Nat.pow_succ]
  omega

theorem Event.strobe (h : Event p e s d) : ∃u, s=P p*u := by
  cases h <;> exact ⟨_,rfl⟩

theorem Event.label (h : Event p e s d) :
    e=base (panel p) (Serial.label (panel p) e)+(d-1) := by
  cases h with
  | reset z =>
    have a : Serial.label (panel p) (base (panel p) z)=z := valid (room (panel p) z).1
    rw [a];rfl
  | photo z i a g => rw [valid g.1];rfl

theorem Event.distance (h : Event p e s d) : d≤e+1 := by have := h.label;omega

theorem Event.room (h : Event p e s d) :
    P p*start e+d≤s ∧ s+d+3<P p*start (e+1) := by
  have w := wide p
  cases h with
  | reset z =>
    let e := base (panel p) z
    have x : 0<4^e := Nat.pow_pos (by decide)
    have y := Nat.mul_le_mul w x
    change P p*start e+0≤P p*start e ∧ P p*start e+0+3<P p*start (e+1)
    unfold start
    rw [Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
    omega
  | photo z i a g =>
    let e := slot (panel p) z i
    obtain ⟨u,v⟩ := margins g.2 i a
    have b := Nat.mul_le_mul_left (P p) u
    have c := Nat.mul_le_mul_left (P p) v
    change P p*start e+(i+1)≤P p*day p z i a ∧
      P p*day p z i a+(i+1)+3<P p*start (e+1)
    have d : i≤e := Nat.le_add_left _ _
    have m := Nat.mul_le_mul_right e w
    change P p*(start e+2*e+1)≤_ at b
    change P p*(day p z i a+e+1)≤P p*start (e+1) at c
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at b
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at c
    omega

theorem Event.positive (h : Event p e s d) : 0<s := by
  have a := h.room.1
  have b := Nat.mul_pos (pos p) (show 0<start e from Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
  omega

theorem Event.cover (h : Event p e s d) (l : 0<excursion s d t) :
    block p t=e ∧ block p (t+1)=e := by
  obtain ⟨a,b⟩ := h.room
  unfold excursion at l
  have lo : start e≤t/P p := (Nat.le_div_iff_mul_le (pos p)).mpr
    (by rw [Nat.mul_comm];split at l <;> omega)
  have hi : (t+1)/P p<start (e+1) := (Nat.div_lt_iff_lt_mul (pos p)).mpr
    (by rw [Nat.mul_comm];split at l <;> omega)
  have x : t/P p≤(t+1)/P p := (Nat.le_div_iff_mul_le (pos p)).mpr (Nat.le.step (Nat.div_mul_le_self _ _))
  exact ⟨readEpoch lo (by omega),readEpoch (by omega) hi⟩

theorem Event.here (h : Event p e s d) : block p s=e :=
  (h.cover (t:=s) (by simp only [excursion,Nat.lt_irrefl,if_false];omega)).1

end Rule30.TrackFlag.Glide
