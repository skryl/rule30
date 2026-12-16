import Rule30.PentaDifferencePlate

/-! One uniform stationary receiver. The western half-line is
period 26. Each successive 984-cell station consists of a fixed
spacer and one plate. There is no end marker. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false

abbrev Stream := Nat → Pair

def edge (i : Nat) : Int := 90+984*↑i
def gate (i : Nat) : Int := edge i + 492
def pin (i : Nat) : Int := gate i+185

def row (s : Stream) : Row := fun i =>
  let z := (i-90).toNat
  if i<90 then lane false 0 (i-90)
  else if z%984<492 then base.testBit (z%984)
  else (patch (s (z/984))).testBit (z%984-492)

theorem plate (s : Stream) (i : Nat) : Strip (row s) (gate i) 492 (patch (s i)) := by
  intro j hj
  let k := (gate i+↑j-90).toNat
  have a : k/984=i := by unfold k gate edge;omega
  have b : k%984=492+j := by unfold k gate edge;omega
  change (if gate i+↑j<90 then _ else if k%984<492 then _ else
    (patch (s (k/984))).testBit (k%984-492))=_
  rw [if_neg (by unfold gate edge;omega),if_neg (by omega),a,b,show 492+j-492=j by omega]

theorem fill (s : Stream) (i : Nat) : Strip (row s) (edge i) 492 base := by
  intro j hj
  let k := (edge i+↑j-90).toNat
  have b : k%984=j := by unfold k edge;omega
  change (if edge i+↑j<90 then _ else if k%984<492 then base.testBit (k%984) else _)=_
  rw [if_neg (by unfold edge;omega),if_pos (by omega),b]

theorem raw (s : Stream) (i : Nat) :
    row s (pin i-1)=(s i).1 ∧ row s (pin i)=false ∧ row s (pin i+1)=(s i).2 := by
  have g := lowGate (s i)
  have p := plate s i
  rw [show pin i-1=gate i+↑(184:Nat) by unfold pin;omega,
    show pin i+1=gate i+↑(186:Nat) by unfold pin;omega,
    show pin i=gate i+↑(185:Nat) by rfl,p _ (by decide),p _ (by decide),p _ (by decide)]
  exact ⟨g.1,g.2.1,g.2.2.1⟩

theorem read (s : Stream) (i : Nat) : run (row s) 1 (pin i)=diff (s i) := by
  have g := raw s i
  rw [run,step,run,g.1,g.2.1,g.2.2]
  rfl

theorem combine {x : Row} {j : Int} {p : Nat} {bs cs : List Piece}
    (h : Cold x j p bs)
    (g : Cold x (j-↑(Pace.width bs)) (p+Pace.offset bs) cs) :
    Cold x j p (bs++cs) := by
  induction bs generalizing j p with
  | nil =>
    rw [Pace.width,Pace.offset,Int.natCast_zero,Int.sub_zero,Nat.add_zero] at g
    exact g
  | cons b bs ih =>
    rw [List.cons_append,Cold]
    rw [Cold] at h
    rw [Pace.width,Pace.offset,←Nat.add_assoc,
      show j-↑(span b+Pace.width bs)=j-↑(span b)-↑(Pace.width bs) by omega] at g
    exact ⟨h.1,ih h.2 g⟩

theorem concatCold {x : Row} {j k : Int} {bs cs : List Piece}
    (h : Cold x j 0 bs) (g : Cold x k 0 cs)
    (e : j-↑(Pace.width bs)=k) (a : Pace.offset bs%17=0) :
    Cold x j 0 (bs++cs) := by
  apply combine h
  rw [e]
  exact g.phase_eq (by omega)

theorem filler (s : Stream) (i : Nat) : Cold (row s) (gate i) 0 spacer := by
  apply Balance.cold
  rw [show Pace.width spacer=492 by decide,show gate i-↑(492:Nat)=edge i by unfold gate;omega,
    show Balance.image 0 spacer=base by decide +kernel]
  exact fill _ _

theorem start (s : Stream) (i : Nat) (a : diff (s i)=false) :
    Cold (row s) (edge (i+1)) 0 (idleStage (s i).1) := by
  have d := geometry (s i).1
  have e : edge (i+1)-↑(Pace.width (route (s i).1))=gate i := by
    unfold gate edge;omega
  refine concatCold ?_ (filler s i) e d.2.2
  apply Balance.cold
  rw [e,d.1,←matchPatch _ a]
  exact plate _ _

end Rule30.Penta.Slant.Difference
