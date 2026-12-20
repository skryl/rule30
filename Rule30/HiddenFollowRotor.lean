import Rule30.HiddenFollowPhaseTapInput

/-!
Three independently writable raw bits on four consecutive moving rays.
At every contact one of the two stored bits changes, selected by the
third bit. That selector is complemented at every contact. The cell
between the two data bits is internal state.
-/
namespace Rule30.HiddenFollow.Phase.Rotor
open HiddenTile
open HiddenTile.Relay (play evolve)
open Ruler (frame)

structure Mem where
  a : Bool
  b : Bool
  sel : Bool
  deriving DecidableEq

def Mem.step (m : Mem) : Mem := ⟨m.a ^^ m.sel, m.b ^^ !m.sel, !m.sel⟩

def Mem.word (m : Mem) := m.a.toNat+4*m.b.toNat+8*m.sel.toNat

def read (q : Nat) : Mem := ⟨q.testBit 0,q.testBit 2,q.testBit 3⟩

def Mem.core (m : Mem) := 16*(body false 24 >>> 349)+m.word

def Loaded (x : Row) (j : Int) (m : Mem) := Strip x (j+345) 492 m.core

def Raw (x : Row) (j : Int) (m : Mem) :=
  x (j+345)=m.a ∧ x (j+347)=m.b ∧ x (j+348)=m.sel

def Mem.cone (m : Mem) := 2^492*(body true 11)+m.core

def Front (x : Row) (j : Int) := Strip x (j+837) 1194 (body true 11)

def Cycle (x : Row) (j : Int) (m : Mem) :=
  Raw x j m ∧ Raw (frame x 6) j m.step ∧ Raw (frame x 22) j m.step.step ∧
  Raw (frame x 31) j m.step.step.step ∧ Loaded (frame x 34) j m

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem check (m : Mem) : m.core<2^492 ∧ read m.core=m ∧
    read (play m.cone 6)=m.step ∧ read (play m.cone 22)=m.step.step ∧
    read (play m.cone 31)=m.step.step.step ∧
    play m.cone 34%2^492=m.core ∧ m.step.step.step.step=m := by
  rcases m with ⟨_|_,_|_,_|_⟩ <;> decide +kernel

variable {x : Row} {j : Int} {m : Mem}

theorem raw {k q : Nat} (r : Strip x (j+345) k q) (l : 4≤k) (e : read q=m) :
    Raw x j m := by
  subst m
  constructor
  · simpa only [Int.natCast_zero,Int.add_zero] using r 0 (by omega)
  exact ⟨by rw [show j+347=j+345+↑(2:Nat) by omega];exact r 2 (by omega),
    by rw [show j+348=j+345+↑(3:Nat) by omega];exact r 3 (by omega)⟩

theorem Loaded.raw (h : Loaded x j m) : Raw x j m := Rotor.raw h (by decide) (check m).2.1

theorem Loaded.cycle (h : Loaded x j m) (e : Front x j) : Cycle x j m := by
  obtain ⟨z,_,a,b,c,d,_⟩ := check m
  have u : Strip x (j+345) 1686 m.cone := by
    have y := Pace.join (j:=j+837) (l:=492) (by rw [show j+837-↑(492:Nat)=j+345 by omega];exact h) e z
    rwa [show j+837-↑(492:Nat)=j+345 by omega] at y
  exact ⟨h.raw,Rotor.raw (evolve u 6) (by decide) a,
    Rotor.raw (evolve u 22) (by decide) b,Rotor.raw (evolve u 31) (by decide) c,
    (evolve u 34).trim (by decide) d⟩

/-- No writes or reads by a host intervene between the contacts. -/
theorem Loaded.repeat (h : Loaded x j m) (e : ∀n : Nat,Front (frame x (34*n)) j) (n : Nat) :
    Cycle (frame x (34*n)) j m := by
  induction n with
  | zero => exact Loaded.cycle (by rw [Nat.mul_zero,Ruler.origin];exact h) (e 0)
  | succ n ih =>
    apply Loaded.cycle _ (e _)
    rw [Nat.mul_succ,Ruler.add]
    exact ih.2.2.2.2

/-- The rightward clock is a sequence of copies of the same cold instruction. -/
def East (x : Row) (j : Int) (p : Nat) := ∀q : Nat,
  Strip x (j+837+1194*↑q) 1194 (body true (p+21*q))

theorem East.active {p : Nat} (h : East x j p) (t : Nat) : East (frame x t) j (p+t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    intro q
    have a : Cold (frame x t) (j+837+1194*↑(q+1:Nat)) (p+t+21*q) [true] := by
      rw [Cold,show j+837+1194*↑(q+1:Nat)-↑(span true)=j+837+1194*↑q by
        rw [show span true=1194 by rfl];omega]
      exact ⟨ih q,trivial⟩
    have b := exposed (b:=true) (ih (q+1))
    have c := a.advance (b.rephase (by omega))
    rw [Cold,show j+837+1194*↑(q+1:Nat)-↑(span true)=j+837+1194*↑q by
      rw [show span true=1194 by rfl];omega,show p+t+21*q+1=p+(t+1)+21*q by omega] at c
    exact c.1

theorem East.start (h : East x j 11) : Front x j := by simpa [Front] using h 0

theorem East.returning (h : East x j 11) (n : Nat) : East (frame x (34*n)) j 11 := by
  intro q
  have a := h.active (34*n) q
  rwa [body,show (11+34*n+21*q)%34=(11+21*q)%34 by omega] at a

theorem running (h : Loaded x j m) (e : East x j 11) (n : Nat) :
    Cycle (frame x (34*n)) j m := h.repeat (fun k => (e.returning k).start) n

end Rule30.HiddenFollow.Phase.Rotor
