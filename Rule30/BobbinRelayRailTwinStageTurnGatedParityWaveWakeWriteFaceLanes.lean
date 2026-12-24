import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceCopy

/-!
The simultaneous control outputs use fixed polarities. Every lower register bit is also available at its own distinct copy location.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def settledAt (x : Row) (o : Int) (T n : Nat) :=
  since x o T (n+1)+period n+1

def nextRow (x : Row) (o : Int) (T t : Nat) : Tape :=
  fun i => rail x o (t+1) (↑(address x o T i)+2)

variable {x : Row} {o : Int} {T t n : Nat}

theorem spaced (h : Drifted x o T) {i j : Nat} (u : i<j) :
    address x o T i+2<address x o T j := by
  have k := strict h u
  have v := gap (taps h i).2.2.2 (taps h j).2.2.2 (by omega)
  omega

theorem outputs (h : Drifted x o T) (l : settledAt x o T n≤t) :
    ∀i≤n,nextRow x o T t i=(!read x o T t i) := by
  intro i u
  unfold settledAt at l
  have b := ready (x:=x) (o:=o) (T:=T) (t:=since x o T (n+1))
      (n:=n+1) (Nat.le_refl _) i (by omega)
  have p : period i≤period n :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right u 2)
  apply copied (taps h i).2.2.2
  unfold readyAt at b
  omega

theorem preserve {v : Tape} {i j : Nat} {a b p q : Bool}
    (h : Drifted x o T) (l : settledAt x o T n≤t) (u : i<n) (w : j<n)
    (r : Panel (read x o T t) v n i j (a ^^ p) (b ^^ q)) :
    Panel (nextRow x o T t) (fun k => !v k) n i j (a ^^ (!p)) (b ^^ (!q)) := by
  have y := outputs h l
  refine ⟨?_,?_,?_⟩
  · rw [y i (by omega),r.1]
    cases a <;> cases p <;> rfl
  · rw [y j (by omega),r.2.1]
    cases b <;> cases q <;> rfl
  intro s g e f
  rw [y s (by omega),r.2.2 s g e f]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
