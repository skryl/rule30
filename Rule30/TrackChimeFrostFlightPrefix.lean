import Rule30.TrackChimeFrostFlightReport

/-! A successful westward flight certifies restoration of a whole
moving prefix. On a fixed eastern edge it authenticates its own
dyadic launch without any clock filter. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def restored (x : Row) (n : Nat) (a : Int) := ∀y,a≤y → Ruler.frame x n y=x y

variable {x : Row} {n : Nat}

theorem more (h : Center.Edge x 15) (n k : Nat) (y : Int)
    (l : y<15-2*↑k) (g : restored x n (y+1)) (b : run x (n+k) (Pulse.column n y k)=false) :
    restored x n y := by
  have t : Pulse.Signal x n y (Ruler.frame x n y) :=
    ⟨by rw [h.2 y (by omega),Bool.false_xor],fun u e => g _ (by omega)⟩
  have a := Pulse.edge t k
  rw [b,(h.after k).2 _ (by omega),Bool.false_xor] at a
  intro z e
  by_cases p : z=y
  · rw [p,←a,h.2 _ (by omega)]
  exact g _ (by omega)

theorem valid (h : Center.Edge x 15) (e : restored x n 15) (k : Nat)
    (t : travels x n k) : left x n k=true := by
  by_cases z : k=0
  · have f := e 15 (Int.le_refl _)
    rw [h.1,Ruler.frame,Int.add_comm] at f
    simpa [z,left,west] using f
  exact ((Bool.and_eq_true _ _).mp (t _ (by omega) (Nat.le_refl _))).1

theorem half (h : Center.Edge x 15) (e : restored x n 15) (k : Nat)
    (t : travels x n k) (s : restored x n (15-2*↑k)) (a : right x n (k+1)=true) :
    restored x n (14-2*↑k) := by
  rw [(transport _ _ _ (valid h e k t)).2,Bool.not_eq_true'] at a
  apply more h n k _ (by omega)
  · rw [show 14-2*(k:Int)+1=15-2*↑k by omega];exact s
  rw [show Pulse.column n (14-2*↑k) k=west n k-1 by unfold Pulse.column west;omega,a]

theorem whole (h : Center.Edge x 15) (e : restored x n 15) (k : Nat)
    (t : travels x n k) : restored x n (15-2*↑k) := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    have s : travels x n k := fun j a b => t j a (by omega)
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp (t _ (by omega) (Nat.le_refl _))
    rw [(transport _ _ _ (valid h e k s)).1,Bool.not_eq_true'] at l
    apply more h n k _ (by omega)
    · rw [show (15:Int)-2*↑(k+1:Nat)+1=14-2*↑k by omega]
      exact half h e k s (ih s) r
    rw [show Pulse.column n (15-2*↑(k+1:Nat)) k=west n k-2 by unfold Pulse.column west;omega,l]

theorem prefixAt (h : Center.Edge x 15) (e : restored x n 15) (j : Nat)
    (g : reaches x n j) : restored x n (-↑j+1) := by
  have a := whole h e _ g.1
  by_cases z : j%2=1
  · rw [show -(j:Int)+1=14-2*↑(7+j/2:Nat) by omega]
    apply half h e _ g.1 a
    rw [show 7+j/2+1=8+j/2 by omega]
    exact g.2 z
  rw [show -(j:Int)+1=15-2*↑(7+j/2:Nat) by omega]
  exact a

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem authentic (n r : Nat) (a : restored (row p w) n 15)
    (g : reaches (row p w) n (addr p w r)) : 2^(origin p w+r) ∣ n := by
  by_cases y : n=0
  · exact y ▸ Nat.dvd_zero _
  obtain ⟨k,b,e,z⟩ := Sieve.valuation n (by omega)
  by_cases l : origin p w+r≤k
  · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 l) ⟨b,e⟩
  have d := Sieve.strict (board p w) (show k<origin p w+r by omega)
  have f := (Short.odd (board p w) k b z).1
  rw [unit,Nat.one_mul,←e] at f
  have v : -(addr p w r:Int)+1≤(board p w).tap k := by
    rw [Clock.tap]
    rw [←positions] at d
    change -(pos (board p w) (origin p w) r:Int)+1≤(origin p w:Int)-↑((board p w).distance k)
    omega
  have j := prefixAt (edge p w) a _ g _ v
  change Ruler.frame (board p w).x n _=(board p w).x _ at j
  rw [j,Bool.xor_true] at f
  simp at f

end Rule30.TrackChime.Frost.Flight
