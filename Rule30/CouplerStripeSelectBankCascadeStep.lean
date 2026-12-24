import Rule30.CouplerStripeSelectBankCascadePhysics

/-! A cascade starts at every pulse past setup. Every
individual path continues through unboundedly many local windows.
The stronger first-01 and receiver assertions hold beyond a separate
threshold for each rank. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray first leave index

structure Start (x : Row) (s t : Nat) : Prop where
  late : s+31≤t
  high : Relay.feed x t 30=true

structure Path (x : Row) (s t n : Nat) : Prop where
  launch : Relay.Fire x (index x s n) (leave x s t n) (command x s t n)
  copy : ray x (leave x s t n+2) (port x s n)=command x s t n
  contact : Relay.feed x (arrive x s t n) (index x s (n+1))=
    (command x s t n ^^ bias x s t n)
  causal : Sensitive (ray x (leave x s t n+2)) (port x s n) (index x s (n+1)) (flight x s n)
  next : First x (index x s (n+1)) (arrive x s t n) (leave x s t (n+1))

structure Link (x : Row) (s t n : Nat) : Prop extends Path x s t n where
  update : Relay.Write x (port x s n) (index x s (n+1)) (leave x s t n+2) (flight x s n)
    (command x s t n) (prior x s t n) (bias x s t n) (branch x s t n)
  returns : Relay.Emits x (index x s (n+1)) (arrive x s t n) (leave x s t (n+1))
    (command x s t (n+1))
  response : leave x s t (n+1)≤arrive x s t n+interval (n+1)+1

variable {x : Row} {s t n : Nat}

theorem path (h : Loaded x s) (t n : Nat) : Path x s t n :=
  ⟨emitsAt h _ _,atPort h _ _,reaches h _ _,sensitive h _ _,after h _ _⟩

theorem linked (h : Loaded x s) (l : settledAt x s (n+1)≤t) : Link x s t n :=
  ⟨path h _ _,writes h (received h l),clean h (received h l),promptly h (received h l)⟩

theorem root (h : Loaded x s) (l : s+31≤t) (p : t%4=3) : Start x s t :=
  ⟨l,(Relay.phase (board h) (by omega)).mpr p⟩

theorem phase (h : Loaded x s) (a : Start x s t) : t%4=3 :=
  (Relay.phase (board h) (by have z := a.late;omega)).mp a.high

theorem successive (h : Loaded x s) (a : Start x s t) :
    Start x s (t+4) ∧ ∀u,t<u → u<t+4 → Relay.feed x u 30=false := by
  have p := phase h a
  have l := a.late
  refine ⟨root h (by omega) (by omega),?_⟩
  intro u b c
  cases e : Relay.feed x u 30
  · rfl
  have k := (Relay.phase (board h) (by omega)).mp e
  omega

theorem limitless (h : Loaded x s) (a : Start x s t) :
    leave x s t 0=t+1 ∧ ∀n, Path x s t n ∧
      leave x s t n+2<leave x s t (n+1) ∧ t+n<leave x s t n := by
  obtain ⟨_,_,_,r⟩ := Relay.every (board h) a.late a.high
  refine ⟨(agree h r).1,?_⟩
  intro n
  have k (i : Nat) : leave x s t i+2<leave x s t (i+1) := by
    have e := (after h t i).1
    unfold arrive at e
    omega
  refine ⟨path h _ _,k n,?_⟩
  induction n with
  | zero => exact late h _ _
  | succ n ih => have z := k n;omega

end Rule30.WriteChain.Select.Bank.Cascade
