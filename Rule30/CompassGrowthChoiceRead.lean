import Rule30.CompassGrowthChoiceArchive

/-!
A single decoder gets a moving row and a radius. The right endpoint
determines the header size and the left the reference time. A short
forward calculation on the high rays reveals the two original
amounts. Together they determine the layout and the current visit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame)

def identify (d : Deck) (t : Nat) : Visit :=
  let j := Odometer.first (fun k => decide (t<10*d.period k)) t.log2
  let p := d.period j
  if t<6*p then ⟨j,true,false,t-5*p⟩ else
  if t<7*p then ⟨j,false,false,t-6*p⟩ else
  if t<8*p then ⟨j,true,true,t-7*p⟩ else
                ⟨j,false,true,t-8*p⟩

theorem identified (d : Deck) {v : Visit} (h : Valid d v) :
    identify d (time d v)=v := by
  obtain ⟨a,b⟩ := interval d h
  have u : v.j≤(time d v).log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    have m : 2^v.j≤2^(d.tape.i+v.j) := Nat.pow_le_pow_right (by decide) (by omega)
    have n : 2^(d.tape.i+v.j)≤d.period v.j := Nat.le_mul_of_pos_left _ d.tape.e.active
    omega
  have seen : Odometer.first (fun k => decide (time d v<10*d.period k))
      (time d v).log2=v.j := by
    apply Tally.found u (decide_eq_true b)
    intro k hk
    have e : d.period (k+1)≤d.period v.j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [d.double] at e
    exact decide_eq_false (by omega)
  simp only [identify,seen]
  rcases v with ⟨j,o,s,r⟩
  have g := (d.bounds j).2.2
  cases o <;> cases s <;> simp [time,Visit.phase,Valid,Visit.control] at h ⊢ <;>
    (repeat' split) <;> simp <;> omega

def radius (x y : Nat) (v : Visit) :=
  max (2*time (layout x y) v) ((input x y).length+1)

def clock (z : Row) (r : Nat) :=
  (r-Odometer.first (fun i => z (↑i-↑r)) r)/2

def width (z : Row) (r : Nat) := r-Odometer.first (fun i => z (↑r-↑i)) r-1

def read (z : Row) (r : Nat) : Nat × Nat × Visit :=
  let u := Tally.crop r z
  let t := clock u r
  let p := operands (retrieve (width u r) t u)
  (p.1,p.2,identify (layout p.1 p.2) t)

theorem measured (x y : Nat) (v : Visit) {r : Nat} (h : radius x y v≤r) :
    let z := row (layout x y) v
    Tally.crop r z=z ∧ clock z r=time (layout x y) v ∧ width z r=(input x y).length := by
  let t := time (layout x y) v
  let z := row (layout x y) v
  let k := (input x y).length
  have m : 2*t≤r := Nat.le_trans (Nat.le_max_left ..) h
  have n : k+1≤r := Nat.le_trans (Nat.le_max_right ..) h
  obtain ⟨a,b,c⟩ := extent x y v
  have s : right x y=↑k+1 := rfl
  change z (-2*↑t)=true at a
  change z (right x y)=true at b
  change ∀ i, i< -2*(t:Int) ∨ right x y<i → z i=false at c
  have l : Odometer.first (fun i => z (↑i-↑r)) r=r-2*t := by
    apply Tally.found (by omega)
    · rw [show (↑(r-2*t:Nat)-↑r:Int)= -2*↑t by omega];exact a
    intro i hi
    exact c _ (.inl (by omega))
  have u : Odometer.first (fun i => z (↑r-↑i)) r=r-(k+1) := by
    apply Tally.found (by omega)
    · rw [show (↑r-↑(r-(k+1):Nat):Int)=right x y by omega];exact b
    intro i hi
    exact c _ (.inr (by omega))
  change Tally.crop r z=z ∧ clock z r=t ∧ width z r=k
  refine ⟨?_,by rw [clock,l];omega,by rw [width,u];omega⟩
  funext i
  rw [Tally.crop]
  split
  · rfl
  exact (c i (by omega)).symm

theorem decoded (x y : Nat) {v : Visit} (h : Valid (layout x y) v)
    {r : Nat} (u : radius x y v≤r) :
    read (row (layout x y) v) r=(x,y,v) := by
  obtain ⟨e,f,g⟩ := measured x y v u
  simp only [read,e,f,g,retained,parsed,identified _ h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
