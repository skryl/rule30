import Rule30.BobbinTrit
import Rule30.BobbinWeftInput

/-! A synchronized three-marker encoding. Each group grows by exactly
five raw cells at every sweep, independently of its input trit. -/
namespace Rule30.ForwardLoom.Bobbin.Trit
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Emits combine)
set_option Elab.async false

def others (d : Digit) := [d+1,d+2]
def triple (d : Digit) := d::others d
def pack (v : Tape) := v.flatMap triple
def width (m n : Nat) := 5*(n+9)*m
def Balanced (v : Tape) (m : Nat) := ∀ n,(layer v n).length=width m n
def time (j : Nat) (v : Tape) : Nat → Nat
  | 0 => j
  | n+1 => time j v n+(layer v n).length

def Placed (x : Word) (j : Nat) (v : Tape) := phase j=4 ∧ line source x j=layer v 0

theorem tripleWidth (d : Digit) (n : Nat) :
    (slot d n).length+(layer (others d) n).length=5*(n+9) := by
  have z (a s : Digit) :
      (tail a s).length+((tail (a+1) s).length+(tail (a+2) s).length)=5*(s.val+9) := by
    decide +revert
  rw [others,layerCons,layerCons,List.length_append,List.length_append,
    show layer [] n=[] from rfl,List.length_nil]
  simp only [slot,List.length_append,copies.length,show Y.length=5 from rfl]
  have g := z d (clock n)
  have h : (clock n).val=n%3 := rfl
  omega

theorem packed (v : Tape) : Balanced (pack v) v.length := by
  intro n
  induction v with
  | nil => simp [pack,layer,width]
  | cons d v ih =>
    rw [pack,List.flatMap_cons,←pack,layerAppend,List.length_append,ih,triple,
      layerCons,List.length_append,tripleWidth,List.length_cons,width,width,Nat.mul_succ _ v.length,
      Nat.add_comm]

theorem sameTime {u v : Tape} {m : Nat} (a : Balanced u m) (b : Balanced v m)
    (j n : Nat) : time j u n=time j v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [time,time,ih,a,b]

variable {x : Word} {v : Tape} {j : Nat}

theorem turn (h : Placed x j v) (n : Nat) :
    phase (time j v n)=4 ∧ line source x (time j v n)=layer v n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have a := Fifo.produced x (time j v n)
    rw [Fifo.read,ih.2,ih.1] at a
    refine ⟨?_,a.trans (transfer v n).2⟩
    obtain ⟨k,g⟩ := layerWidth v n
    have z : time j v n%5=4 := congrArg Fin.val ih.1
    rw [time,g]
    apply Fin.ext
    change (time j v n+5*k)%5=4
    omega

theorem late (j : Nat) (h : v≠[]) (n : Nat) : j+n≤time j v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := wide v h n
    rw [time]
    omega

theorem ongoing (h : Placed x j v) (e : v≠[]) (t : Nat) : line source x t≠[] := by
  intro z
  have p := late j e t
  have a := Bobbin.blank x t (time j v t-t) z
  rw [Nat.add_sub_of_le (by omega),(turn h t).2] at a
  have := wide v e t
  rw [a,List.length_nil] at this
  omega

def loader (d : Digit) := [Y,P,W][d.val]!++X++X
def raw (v : Tape) := v.flatMap loader++zeros 4

theorem prepared (d : Digit) : Emits (loader d) (slot d 0) ∧ (loader d).length=15 := by
  unfold Emits
  decide +revert

theorem prepare (v : Tape) : Emits (v.flatMap loader) (layer v 0) ∧
    (v.flatMap loader).length=15*v.length := by
  induction v with
  | nil => exact ⟨⟨rfl,rfl⟩,rfl⟩
  | cons d v ih =>
    refine ⟨combine (prepared d).1 ih.1,?_⟩
    rw [List.flatMap_cons,List.length_append,(prepared d).2,ih.2,List.length_cons,Nat.mul_succ,
      Nat.add_comm]

theorem rawSize (v : Tape) : (raw v).length=15*v.length+4 := by
  rw [raw,List.length_append,(prepare _).2]
  rfl

theorem loaded (v : Tape) : Placed (raw v) (raw v).length v := by
  constructor
  · rw [rawSize]
    apply Fin.ext
    change (15*v.length+4)%5=4
    omega
  have a := Fifo.produced (raw v) 0
  rw [Nat.zero_add] at a
  exact a.trans (Weft.pad (prepare _).1 _)

end Rule30.ForwardLoom.Bobbin.Trit
