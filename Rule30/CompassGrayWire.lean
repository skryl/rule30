import Rule30.CompassGrayTap

/-!
For each record fix a selector cell, a data cell and a delay.
If this record is visited then the selector is high exactly on
selection. The first high cell above the data in a reference
selection gives the location, independently of all higher digits.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Ruler (frame)
open Pulse (travel)
open Tally (Board point indexed)

structure Wire (x : Row) (y z : Int) (p : Bool) : Prop where
  before : y<z
  flag : x z=p
  gap : ∀ i, y<i → i<z → x i=false
  shield : p=false → x (z+1)=false

namespace Wire
variable {x : Row} {y z : Int} {p : Bool}

theorem action (w : Wire x y z p) : frame x (travel y z) y=(x y ^^ p) := by
  have u := w.before
  cases p with
  | true =>
    have c : HeadContact.Clear x z (z-y).toNat := fun i a b => w.gap i (by omega) b
    have e := c.complement w.flag (by omega)
    rw [HeadContact.write,show z-↑(z-y).toNat=y by omega] at e
    exact e.trans (by simp)
  | false =>
    have s : ∀ i, y<i → i≤y+2*↑(travel y z) → x i=false := by
      intro i a b
      by_cases e : i=z
      · rw [e,w.flag]
      by_cases f : i=z+1
      · rw [f,w.shield rfl]
      exact w.gap i a (by unfold travel at b;omega)
    rw [Pulse.hold s,Bool.xor_false]

theorem changed (w : Wire x y z p) (v : Bool) :
    frame (Pulse.Socket.replace x z v) (travel y z) y=(x y ^^ v) := by
  have a := w.before
  have h : Pulse.Path (Pulse.Socket.replace x z v) y z v := by
    refine ⟨a,by simp [Pulse.Socket.replace],by simp [Pulse.Socket.replace],?_⟩
    intro i lo hi
    rw [Pulse.Socket.replace,if_neg (by omega),w.gap i lo hi]
  rw [h.send,Pulse.Socket.replace,if_neg (by omega)]

end Wire

namespace Panel
variable (q : Panel)

def look (j d : Nat) := q.rowAt (point j 0) (q.receiver j+1+d)
def size (j : Nat) := (q.tap j-q.receiver j-1).toNat
def offset (j : Nat) := Odometer.first (q.look j) (q.size j)
def selector (j : Nat) := q.receiver j+1+q.offset j
def delayAt (j : Nat) := travel (q.receiver j) (q.selector j)

theorem range (j : Nat) : q.receiver j<q.selector j ∧ q.selector j≤q.tap j := by
  have h : q.receiver j<q.tap j := q.decreasing (Nat.lt_succ_self _)
  have e : q.offset j≤q.size j := (Odometer.first_spec ..).1
  unfold size at e
  unfold selector
  omega

theorem reference (j : Nat) :
    Wire (q.rowAt (point j 0)) (q.receiver j) (q.selector j) true := by
  obtain ⟨_,a,b⟩ := Odometer.first_spec (q.look j) (q.size j)
  have l := q.range j
  refine ⟨l.1,?_,?_,by simp⟩
  · have h : q.rowAt (point j 0) (q.tap j)=true := by rw [q.address (visits ..),choice];rfl
    have f : q.look j (q.size j)=true := by
      rw [look,size,show q.receiver j+1+↑(q.tap j-q.receiver j-1).toNat=q.tap j by omega,h]
    change q.look j (q.offset j)=true
    cases e : q.look j (q.offset j)
    · rw [show q.offset j=q.size j from b e,f] at e
      contradiction
    rfl
  intro i lo hi
  unfold selector at hi
  have s : q.look j (i-q.receiver j-1).toNat=false :=
    a _ (show (i-q.receiver j-1).toNat<q.offset j by omega)
  rwa [look,show q.receiver j+1+↑(i-q.receiver j-1).toNat=i by omega] at s

theorem line {n j : Nat} (v : j≤index n) :
    Wire (q.rowAt n) (q.receiver j) (q.selector j) (switch n j) := by
  obtain ⟨a,b⟩ := q.range j
  by_cases z : j=index n
  · have p := q.reference j
    rw [switch,decide_eq_true z]
    exact ⟨a,(q.same z _ a).trans p.flag,
      fun i lo hi => (q.same z i lo).trans (p.gap i lo hi),by simp⟩
  obtain ⟨m,e⟩ := (reached n (j+1)).mpr (by omega)
  have f := (q.carry (Nat.le_refl _) e).1
  have g : q.selector j+1<q.pulse q.cap := by
    have u := q.below j
    have t := q.limit.1
    have s := q.positions
    unfold Board.pulse
    omega
  rw [switch,decide_eq_false z]
  exact ⟨a,f.gap _ a (by omega),fun i lo hi => f.gap i lo (by omega),
    fun _ => f.gap _ (show q.receiver j<q.selector j+1 by omega) g⟩

theorem timely {n j : Nat} (v : j≤index n) :
    0<q.delayAt j ∧ q.delayAt j<q.span n := by
  have s := q.range j
  have a := q.below j
  have b := q.positions
  have u := (q.times 0 (j+1)).2.1
  have f := (q.e.timely (q.i+(j+1))).2.1
  have len : 2^(j+1)≤Tally.stride n := by
    have l := Nat.le_of_dvd (by omega) ((reached n j).mpr v)
    rw [Nat.pow_succ,Tally.stride]
    omega
  have wide := Nat.mul_le_mul_left q.P len
  rw [HeadContact.Train.spacing,Nat.pow_add,←Nat.mul_assoc] at f
  change _≤q.P*2^(j+1) at f
  unfold Board.delay at u
  have z : 0<q.L := Nat.succ_pos _
  unfold delayAt receiver travel Board.span at *
  omega

end Panel
end Rule30.Rotor.Front.Pair.Compass.Gray
