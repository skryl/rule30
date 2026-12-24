import Rule30.BobbinRelayRailTwinStageTurnGatedBundleRun

/-!
Split a long check into kernel-evaluated blocks. Every asserted
intermediate view is checked against the previous one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def link (p q : View) (w l : Nat) :=
  let z := sweep p w l
  z.d == q.d && z.o == q.o && z.h == q.h && z.candidates == q.candidates

def finalCheck (p : View) (t : Trace) (w l : Nat) :=
  let z := sweep p w l
  decide (z.d<1024) && matchesTrace z t

private theorem sweep_add (p : View) (w a b : Nat) :
    sweep p w (a+b)=sweep (sweep p w a) (w >>> a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [←Nat.add_assoc,sweep,ih,sweep,Nat.testBit_shiftRight]

private theorem eq_view {p q : View} {w l : Nat} (h : link p q w l=true) :
    sweep p w l=q := by
  simp only [link,Bool.and_eq_true,beq_iff_eq] at h
  generalize sweep p w l=a at *
  cases a
  cases q
  simp at h
  simp [h]

theorem join {p q : View} {t : Trace} {w a b : Nat} (h : link p q w a=true)
    (f : finalCheck q t (w >>> a) b=true) : finalCheck p t w (a+b)=true := by
  unfold finalCheck
  rw [sweep_add,eq_view h]
  exact f

structure Checked (p : View) (t : Trace) (w l : Nat) : Prop where
  valid : finalCheck p t w l=true

theorem endBlock {p : View} {t : Trace} {w a : Nat}
    (h : finalCheck p t w a=true) : Checked p t w a := ⟨h⟩

theorem glue {p q : View} {t : Trace} {w a b : Nat} (h : link p q w a=true)
    (f : Checked q t (w >>> a) b) : Checked p t w (a+b) := ⟨join h f.valid⟩

theorem certifiedTrain {x : Tape} {n j r w l : Nat} {u v : Trace}
    (s : Steady pulse pulse w l)
    (f : Checked (image u) (train pulse v r) w l)
    (h : At x n (train pulse u j)) (g : Window x n l w.testBit) :
    At x (n+l) (train pulse v (j+r)) := raised s f.valid h g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
