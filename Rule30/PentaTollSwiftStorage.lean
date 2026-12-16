import Rule30.PentaTollSwiftLimit
import Rule30.PentaTollSwiftLineQueue

/-! At every slot of the long initial wait a finite *eastern*
interval carries the whole word. The decoder needs only the slot
number, the length of the word and the common western program. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
open Plan.Packed (pack_bit)
open Eye (record)
open Rule30.Two.Feedback
set_option Elab.async false
variable {α : Type} (c : Code α)

/-- Number of eastern sites retained for decoding at slot j. -/
def span (n j : Nat) := length*(2*(c.period*n)-j)

def store (n j : Nat) (x : Row) : Nat :=
  Plan.Packed.pack (fun i => scene x j (8+↑i)) (c.span n j)

/-- Restore the known stock and packet, place the saved block at
site 8 and fill the rest with zeros. -/
def restore (p : Program) (j z : Nat) : Row := fun i =>
  if i<0 then supply p j i
  else if i<8 then (Five.packet (Eye.state false false)).testBit i.toNat
  else z.testBit (i-8).toNat

def readStored (p : Program) (j z k : Nat) : Bool :=
  if k≤j then false else
    (p (k-1)).admit && run (restore p j z) (length*(k-j)-344) 220

def recover (p : Program) (n j z : Nat) : List α :=
  record c.address (readStored p j z) 0 (2*(c.period*n))

theorem record_eq (a : Nat → α) {v u : Nat → Bool} {n : Nat}
    (h : ∀i,i<n → v i=u i) : record a v 0 n=record a u 0 n := by
  have same (j m : Nat) (l : j+m≤n) :
      Pitch.slide (Eye.names a v) j m=Pitch.slide (Eye.names a u) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Pitch.slide,Pitch.slide,Eye.names,Eye.names,h j (by omega),ih _ (by omega)]
  rw [record,record,same _ _ (by omega)]

variable {c} {w : List α} {p : Program} {x y : Row} {v : Nat → Bool}

theorem Line.blank {u : Nat → Bool} (l : c.Line w u v)
    (active : ∀k,v k=true → u (k/3)=true)
    (j : Nat) (b : j≤c.period*w.length) : u j=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,u,rfl⟩ := (l.initial active j (by have := c.pos;omega)).mp h
  have := (c.rootRange w[i]).1
  rw [Nat.mul_add] at b
  omega

theorem Line.stored (l : c.Line w (Swift.receive p x) v)
    (active : ∀k,v k=true → Swift.receive p x (k/3)=true)
    (e : Fits x p) (j : Nat) (b : j≤c.period*w.length) :
    Idle.Near (c.span w.length j+8) (restore p j (c.store w.length j x)) (scene x j) := by
  have s := e.live j
  have frozen : carry p (Swift.receive p x) j=false := by
    have h := unchanged p (Swift.receive p x) 0 j (fun _ a => l.blank active _ (by omega))
    rw [Nat.zero_add,carry] at h
    exact h
  rw [Ready,pair,l.blank active j b,frozen] at s
  intro i h
  rw [restore]
  split
  · rename_i a
    exact (s.base _ a).symm
  split
  · have a := s.data i.toNat (by omega)
    rwa [show (0:Int)+↑i.toNat=i by omega] at a
  rw [store,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show (8:Int)+↑(i-8).toNat=i by omega]

theorem Line.recover (l : c.Line w (Swift.receive p x) v)
    (active : ∀k,v k=true → Swift.receive p x (k/3)=true)
    (e : Fits x p) (j : Nat) (b : j≤c.period*w.length) :
    c.recover p w.length j (c.store w.length j x)=w := by
  have z := l.stored active e j b
  have h := l.preload active w.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _),Nat.mul_add,
    show c.period*w.length+c.period*w.length=2*(c.period*w.length) by omega] at h
  apply Eq.trans _ h
  apply record_eq
  intro k a
  rw [readStored]
  split
  · exact (l.blank active _ (by omega)).symm
  rename_i r
  have u := view x j (k-j) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at u
  rw [Swift.receive,u,z.later _ (by unfold span length;omega)]

theorem Line.distinct {a : List α} {u : Nat → Bool}
    (l : c.Line w (Swift.receive p x) v) (g : c.Line a (Swift.receive p y) u)
    (hv : ∀k,v k=true → Swift.receive p x (k/3)=true)
    (hu : ∀k,u k=true → Swift.receive p y (k/3)=true)
    (e : Fits x p) (f : Fits y p) (j : Nat) (b : j≤c.period*w.length)
    (m : w.length=a.length) (h : w≠a) :
    c.store w.length j x≠c.store a.length j y := by
  intro eq
  have z := l.recover hv e j b
  rw [eq,m] at z
  exact h (z.symm.trans (g.recover hu f j (by rwa [←m])))

end Rule30.Penta.Toll.Swift.Nine.Code
