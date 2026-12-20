import Rule30.TrackSpoolSpindleWatchFourRun

/-!
An infinite stream of unequal strips. Compute their inverse columns
in parallel. Each strip passes a single target bit to the strip on
its east at each step of the stock construction. A periodic stream
of instructions only needs a finite ring of such registers.
-/
namespace Rule30.TrackSpool.Spindle.StripPlan.Ring
open Ruler (frame)
set_option maxHeartbeats 4800000

abbrev Plan := Nat → Part
def reg (p : Plan) : Nat → Nat → Nat
  | 0,u => (p u).code
  | i+1,u =>
    let z := reg p i u
    let v := (reg p i (u+1)).testBit ((p (u+1)).width-1)
    extend z (bit (p u) z v)%2^(2*(p u).ticks)
def field (p : Plan) (u i : Nat) := (reg p i u).testBit ((p u).width-1)
def parts (p : Plan) (u : Nat) : Nat → List Part
  | 0 => []
  | n+1 => p u::parts p (u+1) n
def Positive (p : Plan) := ∀u,0<(p u).width
def Loaded (x : Row) (j : Int) (p : Plan) (u : Nat) :=
  ∀i : Nat,x (j-1-↑i)=field p u i

variable {x : Row} {j : Int} {p : Plan} {u i k : Nat}

theorem bound (p : Plan) (i u : Nat) : reg p i u<2^(2*(p u).ticks) := by
  cases i
  · exact Nat.lt_of_lt_of_le (p u).bound (Nat.pow_le_pow_right (by decide) (p u).fit)
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem shift (n : Nat) (l : i+k<2*(p u).ticks) :
    (reg p (n+i) u).testBit (k+i)=(reg p n u).testBit k := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,reg,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and,Spindle.high,ih (by omega)]

theorem early (_d : Positive p) (u i : Nat) (l : i<(p u).width) :
    field p u i=(p u).code.testBit ((p u).width-1-i) := by
  have f := (p u).fit
  have e := shift (p:=p) (u:=u) (i:=i) (k:=(p u).width-1-i) 0 (by omega)
  rw [Nat.zero_add,show (p u).width-1-i+i=(p u).width-1 by omega,reg] at e
  exact e

theorem late (d : Positive p) (u i : Nat) :
    field p u ((p u).width+i)=bit (p u) (reg p i u) (field p (u+1) i) := by
  have f := (p u).fit
  have z := d u
  have e := shift (p:=p) (u:=u) (i:=(p u).width-1) (k:=0) (i+1) (by omega)
  rw [Nat.zero_add,show i+1+((p u).width-1)=(p u).width+i by omega,reg,
    Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,Spindle.low] at e
  exact e

theorem stock (d : Positive p) (u n i : Nat) (l : i<width (parts p u n)) :
    bits (parts p u n) i=field p u i := by
  induction n generalizing u i with
  | zero => exact False.elim (Nat.not_lt_zero i l)
  | succ n ih =>
    have e (k : Nat) (r : k≤width (parts p (u+1) n)) :
        state (p u) (bits (parts p (u+1) n)) k=reg p k u := by
      induction k with
      | zero => rfl
      | succ k hk => rw [state,hk (by omega),ih _ _ (by omega)];rfl
    rw [parts,width] at l
    rw [parts,bits,before]
    split
    · exact (early d u i (by omega)).symm
    rw [e _ (by omega),ih _ _ (by omega),←late d,Nat.add_sub_of_le (by omega)]

theorem room (d : Positive p) (u n : Nat) : n≤width (parts p u n) := by
  induction n generalizing u with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [parts,width]
    have := d u
    have := ih (u+1)
    omega

theorem Loaded.ready (h : Loaded x j p u) (d : Positive p) (n : Nat) :
    Ready x j (parts p u n) := by
  intro i l
  rw [h,stock d _ _ _ l]

theorem Loaded.next (h : Loaded x j p u) (d : Positive p) (a : Clear x j (p u)) :
    Loaded (frame x (p u).ticks) (j-↑(p u).width) p (u+1) := by
  intro i
  have f := h.ready d (i+2)
  rw [parts] at f
  have g := f.again a i (room d _ _)
  rw [stock d _ _ _ (room d _ _)] at g
  exact g

end Rule30.TrackSpool.Spindle.StripPlan.Ring
