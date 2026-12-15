import Rule30.TransitSpoolReach

/-!
The incoming answer selects one of two literal records. The
five-tick multiplexer accepts any continuation east of the
two arrival cells and any continuation west of its target.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)

def row (p q : Bool) : Nat → Bool
  | 0 => true
  | 1 => p
  | 2 => true
  | 4 => q
  | 7 => true
  | _ => false

def Record (x : Row) (d : Nat) (p q : Bool) :=
  ∀ i : Nat, i<8 → x (spot d+↑i)=row p q i

private def packet (p q b z : Bool) : Nat → Bool
  | 8 => b
  | 9 => true
  | 10 => z
  | i => row p q i

private def advance (x : Nat → Bool) : Nat → Nat → Bool
  | 0 => x
  | t+1 => fun j => localRule (advance x t j) (advance x t (j+1)) (advance x t (j+2))

private theorem five (p q b z : Bool) :
    advance (packet p q b z) 5 0=(if b then q else p) := by
  decide +revert

private theorem value (x : Row) (j : Int) (v : Nat → Bool)
    (t i : Nat) (e : ∀ l : Nat, i≤l → l≤i+2*t → x (j+↑l)=v l) :
    frame x t (j+↑i)=advance v t i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,advance,e _ (by omega) (by omega)]
  | succ t ih =>
    rw [HeadPilot.tick,advance,
      show j+↑i+1=j+↑(i+1:Nat) by omega,show j+↑i+2=j+↑(i+2:Nat) by omega,
      ih _ (fun l a b => e l (by omega) (by omega)),
      ih _ (fun l a b => e l (by omega) (by omega)),
      ih _ (fun l a b => e l (by omega) (by omega))]

variable {x : Row} {d : Nat} {p q : Bool}

theorem Record.ready (h : Record x d p q) (c : Clear x d) (m : 256∣d) :
    Record (frame x d) d p q := by
  intro i l
  exact (preserved c m _ (by omega) (by unfold spot;omega)).trans (h i l)

theorem mux (h : Record x d p q) (c : Clear x d) (a : x (-1)=true)
    (m : 256∣d) (l : 0<d) :
    frame x (d+5) (spot d)=(if x (-2) then q else p) := by
  let y := frame x d
  let z := y (spot d+10)
  have e (i : Nat) (lo : 0≤i) (u : i≤0+2*5) :
      y (spot d+↑i)=packet p q (x (-2)) z i := by
    by_cases r : i<8
    · have g : packet p q (x (-2)) z i=row p q i := by
        rw [packet] <;> omega
      exact (h.ready c m i r).trans g.symm
    have f : i=8 ∨ i=9 ∨ i=10 := by omega
    rcases f with rfl|rfl|rfl
    · rw [show spot d+↑(8:Nat)=wire d by unfold spot;omega]
      exact carried c l
    · rw [show spot d+↑(9:Nat)=wire d+1 by unfold spot;omega]
      exact heading c a
    rfl
  have r := value y (spot d) _ 5 0 e
  rw [Int.natCast_zero,Int.add_zero,five] at r
  rw [Ruler.add]
  exact r

end Rule30.Transit.Spool
