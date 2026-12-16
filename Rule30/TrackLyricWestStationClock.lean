import Rule30.TrackLyricWestStationRead

/-! Unknown input length. Keep the deletion time and the duration
of writes separately during the initial scan. On detecting its end,
shift the deferred contribution to the now known position. Reuse that
same pair immediately. No sample is taken twice. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

inductive Clock where
  | scan (q s : Nat)
  | live (q : Nat)
deriving DecidableEq, Repr

def width (s : Nat) := if s=0 then 0 else Empty.width s
def push (s r : Nat) := s+8^(width s)*r
def settle (p : CTS.Program) (k : Nat) (r : Pair) : Clock → Clock
  | .scan q s => if read p k q r=none then .live (q+8^k*s) else .scan q s
  | .live q => .live q
def base : Clock → Nat
  | .scan q _ => q
  | .live q => q
def update (p : CTS.Program) (k : Nat) (a : Bool) : Clock → Clock
  | .scan q s => .scan (q+Queue.skip (3*k) a) (push s (Queue.body (Queue.production p (3*k) a)))
  | .live q => .live (Slots.increment p q true a)

def scanAt (p : CTS.Program) (w : Word) (k q s : Nat) (u z : Word) :=
  line p w k=u++z ∧ w.length=k+u.length ∧ s=Queue.body z ∧
  q+(Queue.body w+1)=scale k u

def liveAt (p : CTS.Program) (w : Word) (k q : Nat) :=
  w.length≤k ∧ q+(Queue.body w+1)=scale k (line p w k)

def ready (p : CTS.Program) (w : Word) (k : Nat) : Clock → Prop
  | .scan q s => ∃u z,scanAt p w k q s u z
  | .live q => liveAt p w k q
def settled (p : CTS.Program) (w : Word) (k : Nat) : Clock → Prop
  | .scan q s => ∃a u z,scanAt p w k q s (a::u) z
  | .live q => liveAt p w k q

variable {p : CTS.Program} {w u z : Word} {k q s : Nat} {c : Clock}

theorem digits (z : Word) : width (Queue.body z)=z.length := by
  cases z with
  | nil => rfl
  | cons a u =>
    have g := West.range 0 (a::u)
    rw [scale,Nat.pow_zero,Nat.one_mul,Nat.zero_add,List.length_cons,Nat.pow_succ] at g
    have v := size (a::u)
    have b : Queue.body (a::u)≠0 := by rw [Queue.body];omega
    rw [width,if_neg b,List.length_cons]
    exact Empty.decodedWidth (by omega) (by rw [List.length_cons] at v;omega)

theorem append (u z : Word) : push (Queue.body u) (Queue.body z)=Queue.body (u++z) := by
  rw [push,digits,Queue.append,Nat.pow_mul]

theorem boot (p : CTS.Program) (w : Word) : ready p w 0 (.scan 0 0) := by
  refine ⟨w,[],?_,by omega,rfl,?_⟩
  · rw [List.append_nil];rfl
  simp [scale]

theorem commit (h : scanAt p w k q s [] z) : liveAt p w k (q+8^k*s) := by
  obtain ⟨r,l,rfl,d⟩ := h
  rw [List.nil_append] at r
  rw [scale,Queue.body,Nat.mul_one] at d
  refine ⟨by simp at l;omega,?_⟩
  rw [r,scale,Nat.mul_succ];omega

theorem resolve (b : ready p w k c) :
    settled p w k (settle p k (sample p w k) c) := by
  cases c with
  | live q => exact b
  | scan q s =>
    obtain ⟨u,z,h⟩ := b
    rw [settle,result p h.2.2.2]
    cases u with
    | nil => exact commit h
    | cons a v => exact ⟨a,v,z,h⟩

theorem chosen (b : settled p w k c) :
    read p k (base c) (sample p w k)=(line p w k).head? := by
  cases c with
  | live q => exact result p b.2
  | scan q s =>
    obtain ⟨a,u,z,h⟩ := b
    rw [base,result p h.2.2.2,h.1]
    rfl

end Rule30.TrackLyric.West.Station
