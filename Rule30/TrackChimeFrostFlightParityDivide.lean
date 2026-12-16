import Rule30.TrackChimeFrostFlightParityResult

/-! Realize the station rates by forwarding packet zero,
packet eight, and so on after handoff. Each hop costs one lab tick. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def packet (f : Stream) (i n k : Nat) :=
  (2*(n+unitAt i*k)+i,f (n+unitAt i*k))

def westward (p : Nat × Bool) := (p.1+1,p.2)

theorem nextPacket (f : Stream) (i n k : Nat) :
    packet f (i+1) n k=westward (packet f i n (8*k)) := by
  rw [packet,stretched,packet,westward,Nat.mul_comm 8 (unitAt i),Nat.mul_assoc]
  simp [Nat.add_assoc]

theorem offset (f : Stream) (i n k m : Nat) :
    packet f i (n+unitAt i*m) k=packet f i n (m+k) := by
  rw [packet,packet,Nat.mul_add (unitAt i),Nat.add_assoc n]

theorem handoff (f : Stream) (i n k m : Nat) :
    packet f (i+1) (n+unitAt i*m) k=westward (packet f i n (m+8*k)) := by
  rw [nextPacket,offset]

theorem stencil (f : Stream) (hot : Bool) (i n : Nat) :
    head f hot i n=decode (parity i) hot
      (packet f i n 0).2 (packet f i n 1).2 (packet f i n 2).2 := by
  simp [head,packet,Nat.mul_two,Nat.add_assoc]

def skipBy (b : Bool) : Nat := if b then 4 else 2

theorem barePacket (i n : Nat) (b : Bool) :
    direct i n b=n+unitAt i*skipBy b := by
  cases b <;> simp [direct,skipBy] <;> omega

theorem afterDelay {w u : Word} {f : Stream} {i n : Nat} {b hot : Bool}
    (h : Feed w f) (g : Online.At w i (b::u) n) (l : mode w i n hot)
    {a : Word} {y : Nat} (v : delay f hot i (direct i n b) (Snap.pack a) y) :
    ∃m,skipBy b≤m ∧ y=n+unitAt i*m ∧
      ∀k,packet f (i+1) y k=westward (packet f i n (m+8*k)) := by
  let m := skipBy b+Snap.pack a*8^(b::u).length
  have e : y=n+unitAt i*m := by
    rw [(delayed h g l a y).mp v,barePacket,Online.period,Drum.tail,
      ←Nat.mul_assoc (Snap.pack a),Nat.add_assoc]
    unfold m
    rw [Nat.mul_add,Nat.mul_comm (Snap.pack a*8^(b::u).length)]
  exact ⟨m,Nat.le_add_right _ _,e,fun k => by rw [e,handoff]⟩

theorem atZero (w : Word) (f : Stream) (v : Receives w f) (n : Nat) :
    Message w n (age w+(packet f 0 0 n).1) (packet f 0 0 n).2 := by
  simpa [packet,unitAt,dueAt] using v n

end Rule30.TrackChime.Frost.Flight.Parity
