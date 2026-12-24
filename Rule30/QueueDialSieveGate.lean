import Rule30.QueueDialSieveBit

/-! An arrival gate reads only the current bit and six earlier slots.
To recognize two modulo four, apply the next gate to the even
subsequence. This reaches twelve earlier slots in total. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def gate (q : Nat) (z : Stream) : Bool :=
  if q%3=1 then
    decide ((z 1≠none ∧ z 2=none) ∨ z 0=some 1 ∨ z 2=some 1 ∨
      z 4=some 1 ∨ z 6=some 1)
  else decide (z 0=bit (Ripple.tone q 1) ∨ z 2=bit (Ripple.tone q 1))

def mark (q : Nat) (z : Stream) : Bool :=
  gate q z && !gate (q+1) (fun i => z (2*i))

theorem special (q a : Nat) (p : 0<a) (e : q%3=1) :
    gate q (view q a)=true ↔ a%2=0 := by
  rw [gate,if_pos e,decide_eq_true_eq]
  simp only [view,absent,ne_eq]
  constructor
  · rintro (g|g|g|g|g)
    · omega
    all_goals have := multiple _ _ e g;omega
  intro h
  by_cases r : a=2
  · exact .inl (by omega)
  have u : (a-0)%8=4 ∨ (a-2)%8=4 ∨ (a-4)%8=4 ∨ (a-6)%8=4 := by omega
  exact .inr (u.imp (pulse _ _ e) (fun f => f.imp (pulse _ _ e)
    (fun g => g.imp (pulse _ _ e) (pulse _ _ e))))

theorem usual (q a : Nat) (p : 0<a) (e : q%3≠1) :
    gate q (view q a)=true ↔ a%2=0 := by
  rw [gate,if_neg e,decide_eq_true_eq]
  simp only [view,value,Nat.sub_zero]
  have z := alternate q e
  constructor
  · intro g
    by_cases h : a%2=0
    · exact h
    rw [Ripple.odd q a (by omega)] at g
    have u := g.resolve_left z
    by_cases l : a=1
    · subst a;rw [show 1-2=0 from rfl,Ripple.blank] at u
      simp [bit,Ripple.tone] at u;split at u <;> contradiction
    rw [Ripple.odd q _ (by omega)] at u;contradiction
  intro h
  by_cases l : a%4=2
  · exact .inl (by rw [Ripple.two q a l])
  exact .inr (by rw [Ripple.two q _ (by omega)])

theorem passes (q a : Nat) (p : 0<a) :
    gate q (view q a)=true ↔ a%2=0 := by
  by_cases e : q%3=1
  · exact special q a p e
  exact usual q a p e

theorem decimated (q a : Nat) (e : a%2=0) :
    (fun i => view q a (2*i))=view (q+1) (a/2) := by
  funext i
  rw [view,view,value,value,show a-2*i=2*(a/2-i) by omega,(Ripple.twice q _).2]

theorem marked (q a : Nat) (p : 0<a) :
    mark q (view q a)=true ↔ a%4=2 := by
  rw [mark,Bool.and_eq_true,passes _ _ p]
  by_cases e : a%2=0
  · rw [decimated q a e,(show ∀b : Bool,(!b)=true ↔ b≠true by decide),ne_eq,
      passes _ _ (by omega)]
    omega
  exact iff_of_false (fun g => e g.1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
