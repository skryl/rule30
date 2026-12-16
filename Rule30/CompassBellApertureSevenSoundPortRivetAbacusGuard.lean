import Rule30.CompassBellApertureSevenSoundPortRivetAbacusChoice

/-! No early alarm, even across a full sequence of substitutions.
A propagation bound covers the stationary observer until the
next admission. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Tally (Data unequal)
open Compass.Pulse (Word)

variable {x : Row} {p : Data} {w : Word} {m i j t : Nat}
    {f : Flips} {g u : Bool} {b : Int}

theorem protectedAt {s : Nat} (a : Lower x b s) (h : ∀i<t,¬hit (run x i) b) :
    Lower (run x t) b (s+t) := by
  induction t with
  | zero => exact a
  | succ t ih =>
    exact (ih (fun i l=>h i (by omega))).next (h t (by omega))

theorem Armed.safe (a : Armed x b g) (u : Bool) (i t : Nat)
    (l : t≤158+129*i ∨ (g ^^ u)=false) :
    Lower (run (action x b u) t) (b-41*↑i) (9+i+t) := by
  have h : Lower (action x b u) b 9 := by
    cases u
    · exact a.clock
    exact flipLower a.clock
  apply protectedAt (Fork.westward h i)
  have r := a.signal u
  cases q : g ^^ u with
  | false =>
    rw [q] at r
    change Off _ _ at r
    exact fun _ _=>r i _
  | true =>
    rw [q] at r l
    change Sends _ _ at r
    exact fun j w=>(r i).1.2 j (Nat.lt_of_lt_of_le w (l.resolve_right (by decide)))

theorem Install.initial (h : Install x p w) (v : Good w.length)
    (l : t<request w.length 0) : Lower (run x t) 0 (8+t) := by
  have a := Fork.westward h.lower (13*span w.length)
  rw [show Abacus.sender w.length-41*↑(13*span w.length:Nat)=0
    by unfold Abacus.sender;omega] at a
  apply protectedAt (a.phase (by omega))
  cases q : unequal p with
  | false =>
    have e := h.sender.silent q (13*span w.length)
    rw [show Abacus.sender w.length-41*↑(13*span w.length:Nat)=0
      by unfold Abacus.sender;omega] at e
    exact fun _ _=>e _
  | true =>
    obtain ⟨r,m⟩ := h.sender.transmit q
    have e := (deliver r m (13*span w.length-1)).1
    have z := (requestForm v (j:=0) (by omega)).1
    have d := spanBounds v
    rw [show Abacus.sender w.length-41-41*↑(13*span w.length-1:Nat)=0
      by unfold Abacus.sender;omega] at e
    unfold reach at z
    exact fun _ u=>e.2 _ (by omega)

theorem Install.guard (h : Install x p w) (v : Good w.length)
    (l : t<first w.length ∨ parity (unequal p) f (w.length+1)=false) :
    Lower (movie x w.length f t) 0 (8+t) := by
  rw [movie]
  split
  · exact h.initial v (by omega)
  let j := frame w.length t
  have r : j≤w.length := Nat.min_le_left _ _
  have d := timing v r
  have q := (requestForm v r).1
  have u : request w.length j≤t := by unfold j frame at *;omega
  have e : t-request w.length j≤158+129*hops w.length j ∨
      (parity (unequal p) f j ^^ f j)=false := by
    rcases l with n|n
    · left;unfold first at n;omega
    by_cases a : j=w.length
    · rw [a,←parity]
      exact .inr n
    left
    unfold hops j frame at *
    omega
  have z := (h.armed v f r).safe (f j) _ _ e
  rw [show place w.length j-41*↑(hops w.length j)=0 by unfold place;omega] at z
  unfold reach at q
  exact z.phase (by omega)

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
