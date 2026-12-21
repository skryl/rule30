import Rule30.LampStopCarrier29RimMark

/-! A phase-blind sensor. The tag is always obtained from the untouched plate ahead of
the boundary. No interpretation of clock time enters the predicate. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def stamp (u : Row) (d : Nat) :=
  ∀i : Nat,i<14 → u (-↑d-294-↑i)=mark.testBit i

def seen (u : Row) (d : Nat) := triple (u (1-↑d)) (u (-↑d))

def signal (u : Row) (d : Nat) := stamp u d ∧ seen u d≠cold

/-- The plate whose left and right neighbours cover the signature. -/
def block (t d : Nat) := (t+d+294)/293

variable {fire : Bool} {w : List Bool} {t d j : Nat}

def Clear (fire : Bool) (w : List Bool) (j t : Nat) :=
  ∀u<t,trit (install fire w) (mouth w+293*j) u=mode (phase w+9*j+u)

theorem identify (a : Clear fire w (block t d) t) :
    stamp (run (anchored fire w) t) d ↔
      t+d+2=293*block t d ∧ (phase w+9*block t d+t)%58=0 := by
  let k := block t d
  let r := t+d+295-293*k
  have l : 1≤r := by unfold r k block;omega
  have u : r≤293 := by unfold r k block;omega
  have h := ((cells fire w).drop k).until a
  have eq (i : Nat) (q : i<14) :
      run (anchored fire w) t (-↑d-294-↑i)=(pair (phase w+9*k+t)).testBit (r+i) := by
    rw [shifted,←pair_bit h _ (by omega),Ruler.frame]
    congr 1
    unfold origin r k block
    omega
  rw [←show r=293 ↔ t+d+2=293*block t d by unfold r k block;omega,←unique _ _ l u]
  exact ⟨fun f i q => (eq i q).symm.trans (f i q),fun f i q => (eq i q).trans (f i q)⟩

theorem sight (e : t+d+2=293*j) :
    seen (run (anchored fire w) t) d=trit (install fire w) (mouth w+293*j) t := by
  rw [seen,shifted,shifted,Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame]
  unfold origin
  rw [show (1-↑d+(-↑(mouth w)-1):Int)=2-↑(mouth w+293*j:Nat)+↑t by omega,
      show (-↑d+(-↑(mouth w)-1):Int)=1-↑(mouth w+293*j:Nat)+↑t by omega]

theorem noFalse (a : Clear fire w (block t d) (t+1)) :
    ¬signal (run (anchored fire w) t) d := by
  rintro ⟨h,q⟩
  obtain ⟨e,u⟩ := (identify (t:=t) (d:=d) (fun i l => a i (by omega))).mp h
  rw [sight e,a t (by omega),mode_congr (p:=0) u] at q
  exact q rfl

theorem dormant (w : List Bool) (t d : Nat) : ¬signal (run (anchored false w) t) d :=
  noFalse ((cells false w).relay (fun i _ => locked w i) (block t d))

def sector (w : List Bool) := (arrival w+71)/70
def reportAt (w : List Bool) := arrival w+223*sector w
def position (w : List Bool) := 70*sector w-arrival w-2

theorem position_lt (w : List Bool) : position w<70 := by unfold position sector;omega
theorem atEdge (w : List Bool) : reportAt w+position w+2=293*sector w := by
  unfold reportAt position sector;omega

theorem firstReport (w : List Bool) :
    signal (run (anchored true w) (reportAt w)) (position w) ∧
      run (anchored true w) (reportAt w) (-↑(position w))=
        (!(odd (w.count true) ^^ odd (sector w))) := by
  have e := atEdge w
  have f := recurring w (sector w)
  have k : block (reportAt w) (position w)=sector w := by unfold block;omega
  have a : Clear true w (block (reportAt w) (position w)) (reportAt w) := by
    rw [k];exact f.prior
  refine ⟨⟨(identify a).mpr (by rw [k];exact ⟨e,f.aligned⟩),?_⟩,?_⟩
  · rw [sight e]
    have q := f.raw.2
    rw [mode_congr (p:=0) f.aligned] at q
    exact q
  rw [show (-↑(position w):Int)=↑(reportAt w)+2-293*↑(sector w) by omega]
  exact arrived w _

theorem noEarlier (l : t<reportAt w) (d : Nat) :
    ¬signal (run (anchored true w) t) d := by
  apply noFalse
  intro i b
  apply (recurring w (block t d)).prior
  unfold reportAt sector at l
  unfold block
  omega

theorem oneReport (w : List Bool) (d : Nat) :
    signal (run (anchored true w) (reportAt w)) d ↔ d=position w := by
  have e := atEdge w
  constructor
  · intro h
    have r := recurring w (block (reportAt w) d)
    have g : sector w≤block (reportAt w) d := by
      have := position_lt w
      unfold block
      omega
    have a : Clear true w (block (reportAt w) d) (reportAt w) :=
      fun i l => r.prior i (by unfold reportAt at l;omega)
    have v := ((identify a).mp h.1).1
    have f : block (reportAt w) d≤sector w := by
      apply Nat.le_of_not_gt
      intro l
      exact noFalse (t:=reportAt w) (d:=d) (w:=w) (fire:=true)
        (fun i q => r.prior i (by unfold reportAt at q;omega)) h
    omega
  rintro rfl
  exact (firstReport w).1

end Rule30.LampStop.Carrier29.Rim
