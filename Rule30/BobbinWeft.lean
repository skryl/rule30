import Rule30.ForwardLoomBobbinFifo

/-! A growing array of independently ordered X/Y pairs. Every
third sweep returns the marker with one more generated Y on its
left. No payload bit changes lengths or the common read dates. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
set_option Elab.async false

def Maps (x y : Word) :=
  (scan 4 x).write=4 ∧ children (scan 4 x).ones=y

def pair (m : Word) (b : Bool) := if b then m++Y else Y++m
def lane (m : Word) (r : Nat) (b : Bool) := copies Y r++pair m b
def bank (m : Word) (r : Nat) (v : Word) := v.flatMap (lane m r)
def block (r : Nat) := 5*(r+2)
def width (n r : Nat) := block r*n

variable {x y u v m d : Word} {j r : Nat}

theorem joined (a : Maps x y) (b : Maps u v) : Maps (x++u) (y++v) := by
  rw [Maps,scan.append,a.1]
  exact ⟨b.1,by change children ((scan 4 x).ones++(scan 4 u).ones)=_
                rw [children,List.flatMap_append,←children,←children,a.2,b.2]⟩

theorem letters : Maps Y Y ∧ Maps X P ∧ Maps P Z ∧ Maps Z (Y++X) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem stable (r : Nat) : Maps (copies Y r) (copies Y r) := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih => exact joined letters.1 ih

theorem marked (h : Maps m d) (b : Bool) : Maps (pair m b) (pair d b) := by
  cases b
  · exact joined letters.1 h
  exact joined h letters.1

theorem each (v : Word) (a b : Bool → Word) (h : ∀ i,Maps (a i) (b i)) :
    Maps (v.flatMap a) (v.flatMap b) := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons i v ih => exact joined (h i) ih

theorem transform (v : Word) (r : Nat) (h : Maps m d) : Maps (bank m r v) (bank d r v) :=
  each v _ _ (fun i => joined (stable r) (marked h i))

theorem expand (v : Word) (r : Nat) : Maps (bank Z r v) (bank X (r+1) v) := by
  apply each
  intro i
  have e : lane X (r+1) i=copies Y r++pair (Y++X) i := by
    rw [lane,copies.back,List.append_assoc]
    cases i <;> rfl
  rw [e]
  exact joined (stable r) (marked letters.2.2.2 i)

theorem lengthLane (h : m.length=5) (r : Nat) (b : Bool) : (lane m r b).length=block r := by
  rw [lane,List.length_append,copies.length]
  cases b <;> simp [pair,block,Y,h] <;> omega

theorem length (h : m.length=5) (r : Nat) (v : Word) : (bank m r v).length=width v.length r := by
  induction v with
  | nil => simp [bank,width]
  | cons b v ih =>
    rw [bank,List.flatMap_cons,List.length_append,lengthLane h,←bank,ih,List.length_cons,
      width,width,Nat.mul_succ,Nat.add_comm]

theorem phase4 (j r n : Nat) (h : phase j=4) : phase (j+width n r)=4 := by
  have z : j%5=4 := congrArg Fin.val h
  apply Fin.ext
  change (j+5*(r+2)*n)%5=4
  rw [Nat.mul_assoc]
  omega

theorem sweep (h : m.length=5) (a : phase j=4)
    (z : line source x j=bank m r v) (s : Maps (bank m r v) y) :
    line source x (j+width v.length r)=y := by
  have e := Fifo.produced x j
  rw [Fifo.read,z,a,length h] at e
  exact e.trans s.2

end Rule30.ForwardLoom.Bobbin.Weft
