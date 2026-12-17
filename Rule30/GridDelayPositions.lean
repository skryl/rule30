import Rule30.GridDelayReach

/-!
Locations of the first three taps. In the receiver with bias one
the intervening cell at ray -6 holds a redundancy bit of the low
digit. It supplies the carry into the first waiting tap.
-/
namespace Rule30.Grid.DelayWord.Reservoir
open Ruler (frame)
open Increment (Digit raw)
open HiddenTile (Strip)

def stem (a : Digit) (n : Nat) := (2*raw a+1)*2^(n-6)

set_option maxHeartbeats 1600000 in
theorem literal (a : Digit) (n : Nat) (h : n=6 ∨ n=10) :
    Strip (ref a) (0-↑n) n (stem a n) ∧ stem a n<2^n := by
  have c : ∀ (a : Digit) (b : Bool) (i : Fin 10),
      let n := if b then 6 else 10
      i.val<n → ref a (0-↑n+↑i.val)=(stem a n).testBit i.val ∧ stem a n<2^n := by
    decide +kernel
  rcases h with h|h
  · subst n
    exact ⟨fun i l => (c a true ⟨i,by omega⟩ l).1,(c a true 0 (by decide)).2⟩
  subst n
  exact ⟨fun i l => (c a false ⟨i,l⟩ l).1,(c a false 0 (by decide)).2⟩

theorem state (a : Digit) (n : Nat) (h : n=6 ∨ n=10) (t : Nat) :
    Strip (frame (ref a) t) (0-↑n) n (Receiver.state n (stem a n) t) := by
  induction t with
  | zero => rw [Ruler.origin,Receiver.state];exact (literal a n h).1
  | succ t ih =>
    have z := HiddenTile.Pace.join ih (pair_at a t)
      (Receiver.small (literal a n h).2 t)
    exact z.next.trim (by omega) rfl

def pos (j : Fin 3) : Int := if j.val=0 then -7 else if j.val=1 then -8 else -10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem location : ∀ (a : Digit) (j : Fin 3) (i : Fin 5),
    let x := (Receiver.state 10 (stem a 10) (spacing j.val)).testBit i.val
    let y := (stem a 10).testBit i.val
    (-10+↑i.val=pos j → x≠y) ∧ (pos j< -10+↑i.val → x=y) := by
  decide +kernel

theorem positions (a : Digit) (j : Fin 3) : tap a j.val=pos j := by
  apply (rays a j.val).unique
  have t := state a 10 (.inr rfl) (spacing j.val)
  have u := (literal a 10 (.inr rfl)).1
  have b : -10≤pos j ∧ pos j≤-7 := by unfold pos;split <;> first | omega | split <;> omega
  constructor
  · let i := (pos j+10).toNat
    have z := (location a j ⟨i,by unfold i;omega⟩).1 (by dsimp [i];omega)
    rw [←t i (by unfold i;omega),←u i (by unfold i;omega),
      show (0:Int)-↑(10:Nat)+↑i=pos j by unfold i;omega] at z
    exact z
  intro m h
  by_cases e : -5≤m
  · exact reset a _ _ e
  let i := (m+10).toNat
  have z := (location a j ⟨i,by unfold i;omega⟩).2 (by dsimp [i];omega)
  rw [←t i (by unfold i;omega),←u i (by unfold i;omega),
    show (0:Int)-↑(10:Nat)+↑i=m by unfold i;omega] at z
  exact z

theorem sync : Receiver.state 6 (stem 1 6) 136=stem 1 6 := by decide +kernel

theorem table : ∀ (s : Bool) (p : Digit),
    (Receiver.state 6 (stem 1 6) (Increment.phase s p+1)).testBit 0=
      decide ((Increment.sum 1 p s).val≠3) := by decide +kernel

theorem redundancy (v : Word) (x u : Word) (e : x.length=u.length) (k : Nat) :
    frame (Supply.row x u v k 1) (Supply.time x u v k+1) (-6)=
      decide ((Increment.sum 1 (Supply.digit x u v k) (Drift.direction v)).val≠3) := by
  let t := Supply.time x u v k
  let p := Increment.phase (Drift.direction v) (Supply.digit x u v k)
  have r : (t+1)%136=(p+1)%136 := by
    have z : t%136=p%136 := Supply.phase x u v k
    omega
  have q := state 1 6 (.inl rfl) (t+1) 0 (by decide)
  rw [show (0:Int)-↑(6:Nat)+↑(0:Nat)= -6 by omega,
    Receiver.wrapped (by decide) (by decide) sync,r,
    ←Receiver.wrapped (by decide) (by decide) sync] at q
  have z := Supply.contact_wait (Supply.ready x u v e k 1)
    (Supply.original x u v k 1) t (Nat.le_refl _)
  rw [←table,←q,HiddenTile.advance,HiddenTile.advance,z _ (by decide),z _ (by decide),
    z _ (by decide)]

end Rule30.Grid.DelayWord.Reservoir
