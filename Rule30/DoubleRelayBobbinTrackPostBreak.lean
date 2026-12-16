import Rule30.WatchHeadCanalFerryInfinite
import Rule30.Locality

/-! A uniform two-sided stock medium from the ultimate period of
Ferry. Changing the one exceptional bit of the Ferry wall to one
turns the whole row into a temporal 440-cycle. Conversely any first
mismatch at its exposed phase already holds the traveling register. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (cycle wall medium Held)
set_option Elab.async false

def stock (m : Int) : Row := fun i => cycle.testBit ((m-2-i)%120).toNat

variable {x : Row} {m a b : Int}

theorem shift (g : a%120=b%120) : stock a=stock b := by
  funext i
  rw [stock,stock,show (a-2-i)%120=(b-2-i)%120 by omega]

theorem same (m i : Int) (l : i<m-1) : medium m i=stock m i := by
  rw [medium,wall,if_neg (by omega),stock,show -2-(i-m)=m-2-i by omega]

theorem home (m : Int) : stock m (m-1)=true := by
  rw [stock,show m-2-(m-1)= -1 by omega]
  decide +kernel

theorem notch (m : Int) : medium m (m-1)=false := by
  rw [medium,wall,if_pos (by omega)]

theorem arrive (x : Row) (m : Int) :
    Held x m ↔ (∀i<m-1,x i=stock m i) ∧ x (m-1)=false := by
  constructor
  · intro h
    exact ⟨fun i l => (h i (by omega)).trans (same m i l),
      (h _ (by omega)).trans (notch m)⟩
  rintro ⟨g,u⟩ i l
  rcases (show i=m-1 ∨ i<m-1 by omega) with rfl|e
  · exact u.trans (notch m).symm
  exact (g i e).trans (same m i e).symm

theorem eleven (m : Int) : run (stock m) 11=stock (m-3) := by
  funext i
  let r := m+120*(((i-m)/120)+2)
  have l : i<r-12 := by unfold r;omega
  have g : run (stock r) 11 i=run (medium r) 11 i :=
    light_cone (fun j _ h => (same _ _ (by omega)).symm)
  rw [shift (b:=r) (by unfold r;omega),g,Cable.Ferry.lower _ _ (by omega),
    same _ _ (by omega),shift (a:=r-3) (b:=m-3) (by unfold r;omega)]

theorem rides (m : Int) (k : Nat) : run (stock m) (11*k)=stock (m-3*↑k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih,eleven,show m-3*↑k-3=m-3*↑(k+1:Nat) by omega]

theorem periodic (m : Int) : run (stock m) 440=stock m := by
  rw [show 440=11*40 by decide,rides,shift (b:=m) (by omega)]

theorem repeats (m : Int) (t : Nat) : run (stock m) (t+440)=run (stock m) t := by
  rw [Nat.add_comm,run_add,periodic]

/-- Relative to its own 440-tick translate the first western
difference moves exactly three sites per eleven ticks. -/
theorem apart (h : Held x m) (k : Nat) :
    let i := m-3*↑k-121
    run x (11*k) i=true ∧ run x (11*k+440) i=false ∧
    ∀j<i,run x (11*k) j=run x (11*k+440) j := by
  obtain ⟨a,_⟩ := (arrive ..).mp (h.forever k).1
  obtain ⟨b,c⟩ := (arrive ..).mp (h.forever (k+40)).1
  have f := shift (a:=m-3*↑k) (b:=m-3*↑(k+40:Nat)) (by omega)
  rw [show 11*k+440=11*(k+40) by omega]
  dsimp only
  rw [show m-3*↑k-121=m-3*↑(k+40:Nat)-1 by omega]
  exact ⟨(a _ (by omega)).trans ((congrFun f _).trans (home _)),c,
    fun j e => (a _ (by omega)).trans ((congrFun f _).trans (b _ e).symm)⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
