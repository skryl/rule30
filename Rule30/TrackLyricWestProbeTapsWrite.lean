import Rule30.TrackLyricWestProbeTapsBack

/-! A third pass writes the bits of the next physical command
duration. Its accumulator width is bounded by the fixed production
table. After the last tap it carries the upper quotient home. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (exponent dyadic)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1550

variable {p : CTS.Program} {s m i : Nat}

def cap (p : CTS.Program) := 8^stride p
def width (p : CTS.Program) := 4*cap p+8
abbrev Buffer (p : CTS.Program) := Fin (width p)
def small (c : Card p) : Nat := if c.2 then 1 else 3
def amount (c : Card p) := Queue.body (if c.2 then p.rules c.1 else [])

theorem fits (c : Card p) : amount c<cap p := by
  let w := if c.2 then p.rules c.1 else []
  have l : w.length≤stride p := by
    unfold w
    split
    · exact Nat.le_trans (maxBound (List.mem_ofFn.mpr ⟨_,rfl⟩)) (Nat.le_max_right ..)
    exact Nat.zero_le _
  have b := West.size w
  have a := Nat.pow_le_pow_right (by decide : 0<8) l
  change Queue.body w<8^stride p
  omega

def flush (p : CTS.Program) : Buffer p := ⟨0,by unfold width;omega⟩
def output (b : Buffer p) := decide (b.val%2=1)
def write (c : Card p) (z : Pair) (b : Buffer p) : Buffer p :=
  ⟨b.val/2+(if z.1 then small c else 0)+(if z.2 then 2*amount c else 0),by
    have u := b.isLt
    have l := fits c
    unfold width at u ⊢
    unfold small
    split <;> split <;> first | omega | (split <;> omega)⟩

def marksAt (p : CTS.Program) (s m i : Nat) : Pair :=
  if i=m then blank else signs p s m i
def buffer (c : Card p) (s m : Nat) : Nat → Buffer p
  | 0 => flush p
  | i+1 => write c (marksAt p s m i) (buffer c s m i)

def stash (a r i : Nat) := if i≤a then 2^(a+1-i)*r else 0

theorem deposit (a r i : Nat) :
    stash a r i=2*((if i=a then r else 0)+stash a r (i+1)) := by
  by_cases h : i=a
  · subst i
    rw [stash,stash,if_pos (Nat.le_refl _),if_pos rfl,if_neg (by omega),
      show a+1-a=1 by omega,Nat.add_zero]
  by_cases l : i<a
  · rw [stash,stash,if_pos (by omega),if_neg h,if_pos (by omega),Nat.zero_add,
      show a+1-i=(a+1-(i+1))+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  rw [stash,stash,if_neg (by omega),if_neg h,if_neg (by omega)]

variable (y : Visit p s m)

def Visit.delta := 2^(y.head+1)*small y.card+2^(y.last+1)*(2*amount y.card)

theorem code (l : i≤m) :
    marksAt p s m i=(decide (i=y.head),decide (i=y.last)) := by
  have := spacing y
  by_cases e : i=m
  · rw [marksAt,if_pos e,decide_eq_false (by omega),decide_eq_false (by omega)];rfl
  rw [marksAt,if_neg e,landmarks y (by omega)]

theorem budget (l : i≤m+1) :
    y.delta/2^i=(buffer y.card s m i).val+
      stash y.head (small y.card) i+stash y.last (2*amount y.card) i := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one,buffer,flush]
    dsimp only
    simp [Visit.delta,stash]
  | succ i ih =>
    have a := ih (by omega)
    rw [deposit,deposit y.last] at a
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,buffer,code y (by omega),write]
    dsimp only
    simp only [decide_eq_true_eq]
    omega

theorem outputs (l : i≤m) :
    output (buffer y.card s m i)=y.delta.testBit i := by
  have a := budget y (by omega : i≤m+1)
  rw [deposit,deposit y.last] at a
  rw [output,Nat.testBit_to_div_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem surplus :
    (buffer y.card s m (m+1)).val=y.delta/2^(m+1) := by
  have a := spacing y
  rw [budget y (Nat.le_refl _),stash,stash,if_neg (by omega),if_neg (by omega)]
  simp

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
