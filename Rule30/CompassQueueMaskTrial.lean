import Rule30.CompassQueueMaskTape

/-!
A candidate consists of a block mask and a common clock offset.
Only the width and the bare panel enter the test. A finite sweep of
each mask length suffices, by the full period of the tap.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)

structure Trial where
  mask : Word
  offset : Nat

namespace Trial

def step (c : Trial) (m : Nat) := weight (8^m) c.mask
def width (c : Trial) (m : Nat) := m*c.mask.length
def index (c : Trial) (m r : Nat) := Degree.k (c.width m) r
def date (c : Trial) (m r wait : Nat) := Degree.beginAt (c.width m) r wait+c.offset
def atZero (c : Trial) (m r wait : Nat) :=
  Degree.beginAt (c.width m) r wait+launch 0 (blanks (c.width m))+c.offset

def test (c : Trial) (m r wait : Nat) :=
  let read := Degree.tap Degree.q (c.index m r)
  let z := c.atZero m r wait
  decide (0<c.step m) && read z &&
    (steps m).all (fun i => i==0 || !(read (z+i*c.step m)))

def valid (c : Trial) (m r wait : Nat) :=
  0<c.step m ∧ Degree.tap Degree.q (c.index m r) (c.atZero m r wait)=true ∧
    ∀ i∈steps m, 0<i →
      Degree.tap Degree.q (c.index m r) (c.atZero m r wait+i*c.step m)=false

theorem exact (c : Trial) (m r wait : Nat) :
    c.test m r wait=true ↔ c.valid m r wait := by
  simp only [test,valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    refine ⟨a,b,?_⟩
    intro i h l
    rcases d i h with e|e
    · omega
    exact e
  rintro ⟨a,b,d⟩
  refine ⟨⟨a,b⟩,?_⟩
  intro i h
  by_cases s : i=0
  · exact .inl s
  exact .inr (d i h (by omega))

theorem possible (m r wait : Nat) (p : 0<m) :
    ∃ c : Trial, c.valid m r wait := by
  obtain ⟨h,g⟩ := isolate (8^m) (2*8^m) (room m p)
  let z := Degree.beginAt (m*h) r wait+launch 0 (blanks (m*h))
  obtain ⟨a,d,b,v,x,y⟩ := g Degree.q _ z (space m h r)
  obtain ⟨u,e,rfl⟩ := v
  subst h
  exact ⟨⟨u,a⟩,b,x,fun i t l => y i l (Nat.le_of_lt (small t))⟩

theorem periodic (q : Panel) (k t a : Nat) :
    Degree.tap q k (t+a%(2^k*2))=Degree.tap q k (t+a) := by
  conv => rhs;rw [←Nat.mod_add_div a (2^k*2),←Nat.add_assoc,Nat.mul_assoc (2^k) 2]
  rw [Degree.tap,Degree.tap,q.stride]
  simp

def shorten (c : Trial) (m r : Nat) : Trial :=
  ⟨c.mask,c.offset%(2^(c.index m r)*2)⟩

theorem reduced {c : Trial} {m r wait : Nat} (a : c.valid m r wait) :
    (c.shorten m r).valid m r wait := by
  obtain ⟨p,z,d⟩ := a
  refine ⟨p,?_,?_⟩
  · exact (periodic Degree.q (c.index m r) _ _).trans z
  intro i h l
  let base := Degree.beginAt (c.width m) r wait+launch 0 (blanks (c.width m))
  change Degree.tap Degree.q (c.index m r)
    (base+c.offset%(2^(c.index m r)*2)+i*c.step m)=false
  rw [Nat.add_right_comm,periodic,Nat.add_right_comm]
  exact d i h l

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
