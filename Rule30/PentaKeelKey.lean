import Rule30.PentaKeelBoot

/-! Returning to the same ray after a half-period toggles the bit.
All masks after startup come from successive phases along the ray. -/
namespace Rule30.Penta.Keel
open Sail (panel)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def key (w : Word) (i : Nat) :=
  mark (seed w+slot (rank w.length) i) (rank w.length)

def cipher (w : Word) : Nat → Word → Word
  | _,[] => []
  | k,d::v => (d ^^ key w k)::cipher w (k+1) v

def issued (w : Word) (k : Nat) (v : Word) (n : Nat := 0) :=
  service (station w.length) (rank w.length) (cipher w k v) k n

variable (w : Word)

theorem repeated (s r n : Nat) :
    mark (s+n%2^(r+1)) r=mark (s+n) r := by
  have h := panel.periodic (s+n%2^(r+1)) (r+1) (n/2^(r+1)) _ (panel.decreasing (by omega : r<r+1))
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  exact h.symm

theorem motion (i : Nat) :
    key w i=mark (seed w+(i+1-w.length)) (rank w.length) := by
  rw [key,slot,repeated,show rank w.length/2=w.length by unfold rank;omega]

theorem turns (i : Nat) (l : w.length≤i+1) :
    key w (i+2^rank w.length)=(!key w i) := by
  have v := Nat.two_pow_pos (rank w.length)
  rw [motion,motion,
    show i+2^rank w.length+1-w.length=i+1-w.length+2^rank w.length by omega,
    ←Nat.add_assoc,flip]

theorem early (i : Nat) (l : i<w.length) : key w i=salt w := by
  rw [motion,show i+1-w.length=0 by omega,Nat.add_zero,calibrated]

theorem common (v : Word) (k : Nat) (l : k+v.length≤w.length) :
    cipher w k v=v.map (fun b => b ^^ salt w) := by
  induction v generalizing k with
  | nil => rfl
  | cons a v ih =>
    rw [List.length_cons] at l
    rw [cipher,List.map_cons,early w k (by omega),ih _ (by omega)]

theorem countCipher (v : Word) (k : Nat) : (cipher w k v).length=v.length := by
  induction v generalizing k with
  | nil => rfl
  | cons d v ih => rw [cipher,List.length_cons,List.length_cons,ih]

theorem append (v : Word) (k : Nat) (u : Word) :
    cipher w k (v++u)=cipher w k v++cipher w (k+v.length) u := by
  induction v generalizing k with
  | nil => rfl
  | cons d v ih =>
    rw [List.cons_append,cipher,ih,cipher,List.length_cons,List.cons_append,
      show k+1+v.length=k+(v.length+1) by omega]

variable (p : CTS.Program)
local notation "X" => board w

theorem beginAt : state p X (ready w.length)=issued w 0 w := by
  rw [launch,issued,common w w _ (by omega)]
  rfl

theorem current {i k : Nat} {d : Bool} {v : Word}
    (h : state p X i=issued w k (d::v)) :
    sample p X i=d := by
  have a : (issued w k (d::v)).j≤panel.distance (issued w k (d::v)).r := Nat.le_refl _
  have f : phase (issued w k (d::v))=
      slot (rank w.length) k+2^rank w.length*(d ^^ key w k).toNat := rfl
  unfold board
  rw [value p h a,f]
  change panel.stream _ (Sail.ray (panel.distance (rank w.length)))=d
  rw [where_at,←Nat.add_assoc,panel.stride]
  change (key w k ^^ decide ((d ^^ key w k).toNat%2=1))=d
  cases d <;> cases key w k <;> decide

theorem fresh {i k n : Nat} {v : Word}
    (h : state p X i=issued w k v (n+1)) :
    sample p X i=key w (k+v.length) := by
  have a : (issued w k v (n+1)).j≤panel.distance (issued w k v (n+1)).r := Nat.le_refl _
  have f : phase (issued w k v (n+1))=
      slot (rank w.length) (k+(cipher w k v).length) := rfl
  unfold board
  rw [value p h a,f,countCipher]
  change panel.stream _ (Sail.ray (panel.distance (rank w.length)))=_
  rw [where_at]
  rfl

end Rule30.Penta.Keel
