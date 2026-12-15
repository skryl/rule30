import Rule30.DoubleTapeWave

/-! Every sufficiently low ray receives a conditional toggle.
The same initially stored bit is present on both branches one tick
before the write. The input OR and the written cell are opposite. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
set_option Elab.async false

def lag (i : Nat) := (0x1081326354857687 >>> (4*i)) &&& 15
def prior (i : Nat) := (0x9baf:Nat).testBit i
def enable (i : Nat) (q : Bool) := q ^^ (0xa789:Nat).testBit i

def Store (x : Row) (r : Int) (t : Nat) (a b : Bool) :=
  let z := frame x t
  z r=a ∧ (z (r+1) || z (r+2))=b ∧ frame x (t+1) r=(a ^^ b)

def Changed (x y : Row) (r : Int) (t : Nat) :=
  frame x t r=frame y t r ∧
    (frame x t (r+1) || frame x t (r+2))≠(frame y t (r+1) || frame y t (r+2)) ∧
    frame x (t+1) r≠frame y (t+1) r

def rounds (j r : Int) := (j-1-r).toNat/16
def slot (j r : Int) := 15-(j-1-r).toNat%16
def date (j r : Int) := 8*rounds j r+lag (slot j r)

private def word (q : Bool) := 4882 ||| (mode q <<< 16)

private theorem table (q : Bool) (i : Fin 16) :
    let t := lag i.val
    let w := evolve (word q) t
    i.val+2*(t+1)<32 ∧
    16-i.val≤2*(t+1) ∧ 2*(t+1)≤16-i.val+15 ∧
    w.testBit i.val=prior i.val ∧
    (w.testBit (i.val+1) || w.testBit (i.val+2))=enable i.val q := by
  decide +revert +kernel

variable {x y : Row} {j r : Int} {q : Bool}

private theorem localWrite (h : Fits x j 32 (word q)) (i : Nat) (hi : i<16) :
    Store x (j+i) (lag i) (prior i) (enable i q) := by
  obtain ⟨bound,_,_,a,b⟩ := table q ⟨i,hi⟩
  dsimp only at bound a b
  let y : Row := fun k => (word q).testBit (k-j).toNat
  have p : Packed y j (word q) := by
    intro k
    unfold y
    rw [show (j+k-j).toNat=k by omega]
  have read (k : Nat) (hk : k≤i+2) :
      frame x (lag i) (j+k)=(evolve (word q) (lag i)).testBit k := by
    rw [←p.after]
    apply light_cone
    intro u lo top
    have e := (h (u-j).toNat (by omega)).trans (p (u-j).toNat).symm
    rwa [show j+↑(u-j).toNat=u by omega] at e
  have old := (read i (by omega)).trans a
  have gate : (frame x (lag i) (j+i+1) || frame x (lag i) (j+i+2))=enable i q := by
    rw [show j+i+1=j+↑(i+1:Nat) by omega,show j+i+2=j+↑(i+2:Nat) by omega,
      read _ (by omega),read _ (by omega),b]
  refine ⟨old,gate,?_⟩
  rw [Ruler.add,tick,old,gate]

theorem date.bounds (lo : r<j-48) :
    j-r≤2*↑(date j r+1:Nat) ∧ 2*↑(date j r+1:Nat)≤j-r+15 := by
  obtain ⟨_,a,b,_⟩ := table false ⟨slot j r,by unfold slot;omega⟩
  dsimp only at a b
  unfold date rounds slot at *
  omega

theorem Tail.write (h : Tail x j) (lo : r<j-48) :
    Store x r (date j r) (prior (slot j r)) (enable (slot j r) (x j)) := by
  let k := rounds j r
  have lo' : 3≤k := by unfold k rounds;omega
  have a := (h.shift k).1.head.1
  have b := h.steady k lo'
  have pack : Fits (frame x (8*k)) (j-16*k-16) 32 (word (x j)) := by
    change Fits _ _ (16+16) _
    rw [show j-16*k=j-16*k-16+↑(16:Nat) by omega] at b
    exact a.join b (by decide)
  have out := localWrite pack (slot j r) (by unfold slot;omega)
  rw [show j-16*k-16+↑(slot j r)=r by unfold k rounds slot;omega,Store,←Ruler.add,
    ←Ruler.add,←Nat.add_assoc] at out
  exact out

theorem Tail.contact (h : Tail x j) (g : Tail y j) (ne : x j≠y j) (lo : r<j-48) :
    Changed x y r (date j r) := by
  obtain ⟨a,b,c⟩ := h.write lo
  obtain ⟨d,e,f⟩ := g.write lo
  rw [Changed,a,d,b,e,c,f,enable,enable]
  exact (show ∀ u v w t : Bool, u≠v →
    w=w ∧ (u ^^ t)≠(v ^^ t) ∧ (w ^^ (u ^^ t))≠(w ^^ (v ^^ t)) by decide) _ _ _ _ ne

/-- Any later raw command remains live. One edit there changes
every moving ray below the next three stages. -/
theorem Tail.edit (h : Tail x j) (k : Nat) :
    let z := frame x (8*k)
    let i := j-16*k
    let y := Direction.Cascade.force z i (!z i)
    z i=x j ∧ y i=(!z i) ∧ (∀ v≠i, y v=z v) ∧
      ∀ r<i-48, Changed z y r (date i r) := by
  obtain ⟨g,e⟩ := h.shift k
  refine ⟨e,if_pos rfl,fun _ ne => if_neg ne,?_⟩
  intro r lo
  apply g.contact (g.force _) _ lo
  rw [Direction.Cascade.force,if_pos rfl]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
