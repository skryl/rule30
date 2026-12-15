import Rule30.CompassBellCrestTempoFieldCarryPealTests

/-! A sharper one-sided strip. It retains the disjunction of
the next two unknown cells when Rule 30 forces that disjunction.
On a subsequent high this extra fact recovers a full bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip tick tick_bit)

structure Line where
  size : Nat
  bits : Nat
  flag : Bool

def Line.next (u : Line) : Line :=
  if u.bits.testBit (u.size-1) then
    ⟨if u.flag then u.size else u.size-1,Rule30.HiddenTile.tick u.bits%2^(u.size-1),false⟩
  else ⟨u.size-2,Rule30.HiddenTile.tick u.bits,u.flag || u.bits.testBit (u.size-2)⟩

def Has (x : Row) (j : Int) (u : Line) :=
  Strip x j u.size u.bits ∧
    (u.flag=true → (x (j+↑u.size) || x (j+↑u.size+1))=true)

def shove (u : Line) (d : Bool) : Line :=
  ⟨u.size+2,4*u.bits+d.toNat,u.flag⟩

def rise (u : Line) (d : Bool) := (shove u d).next

def advance (x : Row) (j : Int) (i : Nat) : Bool :=
  localRule (x (j+↑i)) (x (j+↑i+1)) (x (j+↑i+2))

variable {x : Row} {j : Int} {u : Line}

theorem tickAt (x : Row) (j : Int) (i : Nat) :
    Rule30.step x (j+1+↑i)=advance x j i := by
  rw [Rule30.step,advance,show j+1+↑i-1=j+↑i by omega,
    show j+1+↑i=j+↑i+1 by omega,show j+↑i+1+1=j+↑i+2 by omega]

theorem Has.west (h : Has x j u) :
    Strip (Rule30.step x) (j+1) (u.size-2) (Rule30.HiddenTile.tick u.bits) := by
  intro i l
  rw [tickAt,advance,tick_bit,h.1 _ (by omega),
    show j+↑i+1=j+↑(i+1:Nat) by omega,show j+↑i+2=j+↑(i+2:Nat) by omega,
    h.1 _ (by omega),h.1 _ (by omega)]

theorem Has.high (h : Has x j u) (l : 2≤u.size) (p : u.bits.testBit (u.size-1)=true) :
    Strip (Rule30.step x) (j+1) (u.size-1) (Rule30.HiddenTile.tick u.bits) := by
  intro i g
  by_cases r : i<u.size-2
  · exact h.west _ r
  rw [tickAt,advance,tick_bit,h.1 _ (by omega),
    show j+↑i+1=j+↑(u.size-1:Nat) by omega,h.1 _ (by omega),
    show i+1=u.size-1 by omega,p]
  simp [localRule]

theorem Has.next (h : Has x j u) (l : 2≤u.size) :
    Has (Rule30.step x) (j+1) u.next := by
  rw [Line.next]
  split
  · rename_i p
    refine ⟨?_,by simp⟩
    intro i g
    change i<(if u.flag then u.size else u.size-1) at g
    change _=(Rule30.HiddenTile.tick u.bits%2^(u.size-1)).testBit i
    rw [Nat.testBit_mod_two_pow]
    by_cases v : i<u.size-1
    · simp [v,h.high l p _ v]
    split at g
    · rename_i f
      have a := h.2 f
      rw [tickAt,advance,localRule,h.1 _ g,show j+↑i+1=j+↑u.size by omega,
        show j+↑i+2=j+↑u.size+1 by omega,a,show i=u.size-1 by omega,p]
      simp
    omega
  rename_i p
  refine ⟨h.west,?_⟩
  intro a
  have u0 := h.1 (u.size-2) (by omega)
  have u1 := h.1 (u.size-1) (by omega)
  rw [Bool.eq_false_iff.mpr p] at u1
  have d := h.2
  change (u.flag || u.bits.testBit (u.size-2))=true at a
  change (Rule30.step x (j+1+↑(u.size-2:Nat)) ||
    Rule30.step x (j+1+↑(u.size-2:Nat)+1))=true
  rw [Rule30.step,Rule30.step,localRule,localRule,
    show j+1+↑(u.size-2:Nat)-1=j+↑(u.size-2:Nat) by omega,
    show j+1+↑(u.size-2:Nat)+1-1=j+↑(u.size-1:Nat) by omega,
    show j+1+↑(u.size-2:Nat)+1=j+↑u.size by omega,
    show j+1+↑(u.size-2:Nat)=j+↑(u.size-1:Nat) by omega,u0,u1]
  exact (show ∀a b c z : Bool,(a=true → (c||z)=true) → (a||b)=true →
    ((b^^(false||c))||(false^^(c||z)))=true by decide) _ _ _ _ d a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
