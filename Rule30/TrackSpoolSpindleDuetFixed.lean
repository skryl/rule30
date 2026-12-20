import Rule30.TrackSpoolSpindleDuetRank

/-!
Real two-counter encoder. Any independent pair stream generating its
initial word runs the first 96 epochs of the fixed source, with each
complete configuration obtained at the same sample positions for fixed
geometry. The halt equivalence below concerns only the abstract source.
-/
namespace Rule30.TrackSpool.Spindle.Duet.Fixed
open DoubleRelay.Bobbin
open Reel.Rank.Fixed (alphabet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4200

def grid (x : Nat) := Reel.Rank.grid alphabet Reel.Rank.Fixed.machine (Reel.Rank.Fixed.initial x).length
def board (x k : Nat) (u : List Operands) := seed Track.Fixed.P (grid x) 23 23 k u
def sample (x k : Nat) (u : List Operands) (i : Nat) :=
  Duet.sample Track.Fixed.P (grid x) 23 23 k u i
def pairs (x k : Nat) := (Switch.Universal.word x).map (encode k)

theorem installed (x k : Nat) : inputWord k (pairs x k)=Switch.Universal.word x :=
  recoverWord k _

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem suitable :
    let x := Universal.number p s
    Reel.Rank.Valid Track.Fixed.P (Switch.Universal.word x) (grid x) 23 23 := by
  let x := Universal.number p s
  have g := Reel.Rank.Counter.doubling Universal.program (Track.Fixed.start x)
    (Universal.active p s) (Reel.Rank.Fixed.nonzero p s)
  have v := valid alphabet Reel.Rank.Fixed.machine (Weave.Counter.Small.nonempty Universal.program)
    (Weave.Counter.Small.present (Track.Fixed.start x)) g
  rw [Reel.Rank.Fixed.turns] at v
  exact v

theorem two {k : Nat} {u : List Operands}
    (e : inputWord k u=Switch.Universal.word (Universal.number p s)) :
    let x := Universal.number p s
    let w := Reel.Rank.Fixed.initial x
    let y := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    (∀i,i≤96 → sample x k u i=iterateSource CTS.next y (Code.elapsed y i)) ∧
    Reel.Rank.represents alphabet Reel.Rank.Fixed.machine (Track.step Reel.Rank.Fixed.machine w) (sample x k u 48) ∧
    Reel.Rank.represents alphabet Reel.Rank.Fixed.machine (Track.step Reel.Rank.Fixed.machine (Track.step Reel.Rank.Fixed.machine w))
      (sample x k u 96) ∧
    (Halts CTS.next CTS.halted y ↔ Halts (Two.step p) (Two.stopped p) s) := by
  have h := Reel.Rank.Fixed.two p s
  have t := runTwo (suitable p s) e
  refine ⟨t,?_,?_,h.2.2.2⟩
  · have j : sample (Universal.number p s) k u 48=Reel.Rank.Fixed.sample (Universal.number p s) 48 :=
      (t 48 (by decide)).trans (h.1 48 (by decide)).symm
    rw [j];exact h.2.1
  have j : sample (Universal.number p s) k u 96=Reel.Rank.Fixed.sample (Universal.number p s) 96 :=
    (t 96 (by decide)).trans (h.1 96 (by decide)).symm
  rw [j];exact h.2.2.1

end Rule30.TrackSpool.Spindle.Duet.Fixed
