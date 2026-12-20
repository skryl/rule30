import Rule30.HiddenTileRelayPulse

/-!
A stored address a and two independent stored bits b,c in the same
80-cell record. A single high at offset 76 requests a read. The
first 62 boundary pairs are independent even of the request.
Offset zero is a guard. Offsets 81 through 158 are three ordinary
period-17 background tiles, identical on all inputs.
-/
namespace Rule30.HiddenFollow
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def select (a b c : Bool) := if a then c else b

def bits (q a b c : Bool) : Nat :=
  0x394a7e8e529fa394a7e8e529fa394a1b593686d6 ^^^
  (q.toNat <<< 76) ^^^ (a.toNat * 0x180000000000000000000) ^^^
  (b.toNat * 0x1900000000000) ^^^ (c.toNat * 0x1bc00)

def tone (t : Nat) : Nat := (0x6cd8d8d99b36363666cd8d8d99b3636 >>> (2*t)) % 4

def agree : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, p, s => decide (p%4=tone s) && agree n (tick p) (s+1)

theorem commute (p t : Nat) : play (tick p) t=play p (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [play,ih];rfl

theorem agreement {n p s : Nat} (h : agree n p s=true) (t : Nat) (l : t<n) :
    play p t % 4=tone (s+t) := by
  induction n generalizing t p s with
  | zero => omega
  | succ n ih =>
    rw [agree,Bool.and_eq_true,decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [← commute,show s+(t+1)=s+1+t by omega]
      exact ih h.2 _ (by omega)

theorem checked : ∀ q a b c, agree 62 (bits q a b c) 0=true := by decide +kernel

theorem table : ∀ q a b c,
    (bits q a b c).testBit 76=q ∧
    (play (bits q a b c) 1).testBit 80=a ∧
    (play (bits q a b c) 10).testBit 48=(!b) ∧
    (play (bits q a b c) 36).testBit 16=(!c) ∧
    (play (bits q a b c) 61).testBit 2=(!(q && select a b c)) ∧
    (play (bits q a b c) 62).testBit 0=(q && select a b c) := by decide +kernel

def Record (x : Row) (j : Int) (q a b c : Bool) := Strip x j 159 (bits q a b c)

variable {x : Row} {j : Int} {q a b c : Bool}

theorem Record.pair (h : Record x j q a b c) (t : Nat) (l : t<62) :
    Strip (frame x t) j 2 (tone t) := by
  have v := agreement (checked q a b c) t l
  rw [Nat.zero_add] at v
  exact (evolve h t).trim (by omega) v

theorem Record.cells (h : Record x j q a b c) :
    x (j+76)=q ∧ run x 1 (j+81)=a ∧ run x 10 (j+58)=(!b) ∧
    run x 36 (j+52)=(!c) ∧ run x 61 (j+63)=(!(q && select a b c)) ∧
    run x 62 (j+62)=(q && select a b c) := by
  obtain ⟨r,s,u,v,w,y⟩ := table q a b c
  refine ⟨(h 76 (by decide)).trans r,?_,?_,?_,?_,?_⟩
  · simpa [frame,Int.add_assoc] using ((evolve h 1) 80 (by decide)).trans s
  · simpa [frame,Int.add_assoc] using ((evolve h 10) 48 (by decide)).trans u
  · simpa [frame,Int.add_assoc] using ((evolve h 36) 16 (by decide)).trans v
  · simpa [frame,Int.add_assoc] using ((evolve h 61) 2 (by decide)).trans w
  · simpa [frame] using ((evolve h 62) 0 (by decide)).trans y

/-- This conclusion only uses the initial 159 cells. -/
theorem Record.read (h : Record x j q a b c) :
    run x 62 (j+62) =
      (x (j+76) && !(if run x 1 (j+81) then run x 36 (j+52) else run x 10 (j+58))) := by
  obtain ⟨r,s,u,v,_,y⟩ := h.cells
  rw [r,s,u,v,y]
  cases a <;> simp [select]

end Rule30.HiddenFollow
