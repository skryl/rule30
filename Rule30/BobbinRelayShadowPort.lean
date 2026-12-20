import Rule30.BobbinRelayShadowLoop

/-!
A receiver for any first-layer result. The same eight-site adapter
works for both results and for all three incoming second-layer states.
A changed first-layer site steers the second layer every three rays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Port
open RingScan Carry Control
set_option Elab.async false

def link : Tape := fun i => (0x66:Nat).testBit i

structure Ready (x : Tape) (n : Nat) (q : Bool) : Prop where
  entry : state x n=key q
  tail : drop x n=link

structure Wire (y : Tape) (p : Nat) (q : Bool) : Prop where
  level : ∀ i≥p, y i=q
  start : state y p=cold

variable {x y : Tape} {p n : Nat} {q : Bool}

theorem settle (q : Bool) (r : Carry) :
    carry (key q) link 9=key q ∧ carry r (send (key q) link) 9=cold := by
  cases r <;> decide +revert +kernel

theorem empty (i : Nat) (hi : 9≤i) : link i=false := by
  apply Nat.testBit_lt_two_pow
  have h := Nat.pow_le_pow_right (by decide : 0<2) hi
  exact Nat.lt_of_lt_of_le (by decide : 0x66 < 2^9) h

theorem steady (q : Bool) (i : Nat) (hi : 9≤i) : carry (key q) link i=key q := by
  induction hi with
  | refl => exact (settle q cold).1
  | @step i l ih => rw [carry,ih,empty i l];cases q <;> rfl

theorem Ready.wire (h : Ready x n q) : Wire (scan x) (n+9) q := by
  constructor
  · intro i hi
    rw [scan,show i+1=n+(i+1-n) by omega,along,h.entry,h.tail,steady _ _ (by omega)]
    cases q <;> rfl
  rw [along,handover,h.entry,h.tail]
  exact (settle _ _).2

theorem three (u v : Bool) :
    (((key v).next u).next u).next u=key v := by decide +revert +kernel

theorem again {z : Tape} (h : ∀ i≥p, z i=q) (v : Bool)
    (e : state z p=key v) (m : Nat) : state z (p+3*m)=key v := by
  induction m with
  | zero => exact e
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,state,state,state,ih,h _ (by omega),
        h _ (by omega),h _ (by omega),three]

theorem Wire.later (h : Wire y p q) (m : Nat) : Wire y (p+3*m) q :=
  ⟨fun i hi => h.level _ (by omega),again h.level false h.start m⟩

theorem Wire.open (h : Wire y p q) : scan y p=q := by
  rw [scan,state,h.start,h.level _ (by omega)]
  cases q <;> rfl

theorem Wire.overwrite (h : Wire y p q) (v : Bool) (m : Nat) :
    scan (replace y p v) (p+3*m)=v := by
  have first : state (replace y p v) (p+1)=key v := by
    have prior : state (replace y p v) p=state y p :=
      before (fun i lt => if_neg (by omega))
    rw [state,prior,h.start,replace,if_pos rfl]
    cases v <;> rfl
  have rest (i : Nat) (hi : p+1≤i) : replace y p v i=q :=
    (if_neg (by omega : i≠p)).trans (h.level _ (by omega))
  rw [scan,show p+3*m+1=p+1+3*m by omega,again rest v first]
  cases v <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Port
