import Rule30.DoubleRelaySlopeCount

/-!
The two credit trajectories have matching lower rows and opposite
modes. At the same next opening one holds Y = n and the other
holds Y = 2n+1. The same separation law applies again after
any chosen number of further transfers.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Wire (At site)
open Fixed (Bits)

def receipts (m : Nat) (x : Row) (bs : Bits) :=
  let s := site m (Frame.deck (Frame.suffix bs)).length
  (x s).toNat+count (Frame.credit bs 1).length x s

def later (x : Row) (bs : Bits) := run x (Frame.delay bs.length)

structure Return (m : Nat) (bs : Bits) (x : Row) (q : Bool) : Prop where
  now : Track m x (Frame.suffix bs) q (scan (value bs) 0 q)
  measured : receipts m x bs=amount (value bs) q
  again : Track m (later x bs) (Frame.plan bs) q (returnTo (value bs) q)

structure Fork (m : Nat) (bs : Bits) (x y : Row) (q : Bool) : Prop where
  left : Return m bs x q
  right : Return m bs y (!q)
  separation :
    (receipts m x bs=value bs ∧ receipts m y bs=2*value bs+1) ∨
    (receipts m y bs=value bs ∧ receipts m x bs=2*value bs+1)
  future : ∀ i≤(Frame.suffix bs).length,
    Pair.Preserved (run x (143*i)) (run y (143*i))
      (site m (Frame.deck (Frame.suffix bs)).length-99*↑i)
  verdict :
    Wire.flow (Frame.deck (Frame.suffix bs)) (!q)=(!Wire.flow (Frame.deck (Frame.suffix bs)) q)

variable {m : Nat} {x y : Row} {bs : Bits} {q b : Bool}

theorem returned (e : Frame.Peak bs) (h : At m x (Frame.deck (Frame.suffix bs)) q) :
    Return m bs x q := by
  refine ⟨returnScan (.inr e) h,?_,returnLevel e (Frame.creditRun h)⟩
  dsimp only [receipts]
  rw [h.bit]
  exact credited (.inr e) h

theorem opposite (e : Frame.Peak bs) (h : At m x (Frame.deck (Frame.suffix bs)) q)
    (g : At m y (Frame.deck (Frame.suffix bs)) (!q)) : Fork m bs x y q := by
  have a := returned e h
  have c := returned e g
  refine ⟨a,c,?_,fun i l => Pair.preserve (Frame.subsequent h g i l),?_⟩
  · rw [a.measured,c.measured]
    cases q
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩
  rw [Frame.result (.inr e),Frame.result (.inr e),complement]

theorem Fork.distance (h : Fork m bs x y q) :
    max (receipts m x bs) (receipts m y bs)=
      min (receipts m x bs) (receipts m y bs)+value bs+1 := by
  rcases h.separation with ⟨a,d⟩|⟨a,d⟩ <;> omega

def wait (p : Bits) (b : Bool) (rs : Bits) :=
  Frame.delay (p++b::rs).length+Frame.elapsed p (b::rs)+Frame.delay rs.length+143

theorem stage (p : Bits) (h : At m x (Frame.deck (Frame.suffix (p++b::bs))) q) :
    At m (run x (wait p b bs)) (Frame.deck (Frame.suffix bs)) (mix b (mix (tm (value p)) q)) := by
  have z := Frame.debitRun (Frame.walk p (Frame.creditRun h))
  have a := (Frame.pass z).copy
  rw [←run_add] at a
  rw [wait,run_add,run_add,run_add]
  exact a

theorem Fork.repeated (p : Bits) (e : Frame.Peak bs) (h : Fork m (p++b::bs) x y q) :
    Fork m bs (run x (wait p b bs)) (run y (wait p b bs)) (mix b (mix (tm (value p)) q)) := by
  have r := stage p h.right.now.ready
  rw [complement,complement] at r
  exact opposite e (stage p h.left.now.ready) r

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
