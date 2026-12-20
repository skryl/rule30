import Rule30.LampStopShuttleRows

/-!
The raw input and first generated mark can each be replaced
independently per ticket. Only the selected marks are editable.
All four corresponding marks and every pad in epoch two follow
the replacement assignment, on a separate comparison orbit.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

def pin (m k e : Nat) := port m k e+90
def patch (y : Row) (m e : Nat) (w : Word) : Row := fun i =>
  let k := (pin m 0 e-i).toNat/2608
  if i=pin m k e then w[k]?.getD (y i) else y i

def before (e : Nat) (b : Bool) := evolve (trit.command (command b)) (age e)
def edited (e : Nat) (b a : Bool) :=
  if b=a then before e b else before e b ^^^ (2^90)
def later (j e : Nat) (b a : Bool) := evolve (edited j b a) (age e-age j)

variable {x : Row} {m k i j e : Nat} {b a : Bool} {u v : Word}

theorem aligned (m k e : Nat) : (pin m 0 e-pin m k e).toNat/2608=k := by
  unfold pin port anchor
  omega

theorem exactly (x : Row) (m e : Nat) (u : Word) (i : Int) :
    patch x m e u i≠x i ↔ ∃ k a,i=pin m k e ∧ u[k]?=some a ∧ x i≠a := by
  constructor
  · let k := (pin m 0 e-i).toNat/2608
    intro h
    unfold patch at h
    dsimp only at h
    by_cases p : i=pin m k e
    · rw [if_pos p] at h
      cases g : u[k]? with
      | none => rw [g] at h;exact False.elim (h rfl)
      | some a =>
        rw [g] at h
        exact ⟨k,a,p,g,Ne.symm h⟩
    rw [if_neg p] at h
    exact False.elim (h rfl)
  rintro ⟨k,a,rfl,h,q⟩
  simp [patch,aligned,h,Ne.symm q]

theorem chosen (h : v[k]?=some a) (l : i<326) :
    patch x m e v (port m k e+↑i)=if i=90 then a else x (port m k e+↑i) := by
  by_cases t : i=90
  · subst i
    rw [if_pos rfl,show port m k e+↑(90:Nat)=pin m k e by rfl]
    simp [patch,aligned,h]
  rw [if_neg t]
  apply Classical.byContradiction
  intro q
  obtain ⟨n,_,f,_⟩ := (exactly _ _ _ _ _).mp q
  unfold pin port anchor at f
  omega

private theorem mark (b : Bool) (h : j≤1) : (before j b).testBit 90=b := by
  rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> cases b <;> decide +kernel

theorem programmed (h : Has x (anchor m k) 326 (trit.command (command b)))
    (u : v[k]?=some a) (l : j≤1) :
    Has (patch (run x (age j)) m j v) (port m k j) (326-2*age j) (edited j b a) := by
  have q : Has (run x (age j)) (port m k j) (326-2*age j) (before j b) :=
    h.after _ (by unfold age;split <;> (try split) <;> decide)
  intro i r
  rw [chosen u (by omega),←q i r,edited]
  by_cases p : i=90
  · subst i
    rw [if_pos rfl]
    split
    · rename_i t;exact (mark b l).trans t
    rw [Nat.testBit_xor,mark b l,Nat.testBit_two_pow]
    cases a <;> cases b <;> simp_all
  rw [if_neg p]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (Ne.symm p),Bool.xor_false]

private theorem chart : ∀ j : Fin 2,∀ e : Fin 3,∀ b a : Bool,j.val≤e.val →
    trace (fun i => (later j.val e.val b a).testBit i.val) e.val=message e.val a ∧
    (later j.val e.val b a).testBit 186=true := by decide +kernel

theorem replaced (h : Has x (anchor m k) 326 (trit.command (command b)))
    (u : v[k]?=some a) (l : j≤1) (r : j≤e) (s : e≤2) :
    let y := run (patch (run x (age j)) m j v) (age e-age j)
    slice y m k e=message e a ∧ y (port m k e+186)=true := by
  have lo : age j≤age e ∧ age e≤60 := by
    unfold age
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have p : Has (run (patch (run x (age j)) m j v) (age e-age j))
      (port m k e) 206 (later j e b a) := by
    rw [show port m k e=port m k j+↑(age e-age j:Nat) by unfold port;omega]
    exact (programmed h u l).after _ (by omega)
  have f := chart ⟨j,by omega⟩ ⟨e,by omega⟩ b a r
  dsimp only
  constructor
  · rw [slice,←f.1]
    exact congrArg (fun g => trace g e) (funext fun i => (p i.val i.isLt).symm)
  exact (p 186 (by decide)).symm.trans f.2

end Rule30.LampStop.Shuttle
