import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoBell
import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoFifo

/-! Finite independent blocks on pure stock. The only variable initial cells per block are offsets 9 and 13. The extra western rows in the proof agree throughout each local computation cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open Packet

def pitch (n : Nat) : Int := 180*↑n
def fromSite (n i : Nat) : Int := 30*↑n+↑(180*n*i)
def edge (n i : Nat) := fromSite n i-pitch n+15
def inside (d : Int) (s : Int) := d≤s ∧ s<d+15
instance (d s : Int) : Decidable (inside d s) := by unfold inside;infer_instance

def edits (p : Data) (n i : Nat) (s : Int) :=
  if inside (fromSite n i) s then
    stock s ^^ (load (p i).1 (p i).2).testBit (s-fromSite n i).toNat
  else false

def board (p : Data) (n : Nat) : Row := fun s =>
  stock s ^^ (List.range n).any (fun i => edits p n i s)

def localRow (p : Data) (n i : Nat) : Row := fun s =>
  if s<fromSite n i then stock s else board p n s

variable {n i j : Nat} {p : Data} {s d : Int}

theorem sep (n : Nat) (e : i<j) : fromSite n i+pitch n≤fromSite n j := by
  have a := Nat.mul_le_mul_left (180*n) e
  rw [Nat.mul_succ] at a
  unfold fromSite pitch
  omega

theorem phase (n i : Nat) : fromSite n i%15=0 := by
  unfold fromSite
  rw [Nat.mul_assoc]
  omega

theorem outside (h : ∀j<n,¬inside (fromSite n j) s) (p : Data) :
    board p n s=stock s := by
  have z : (List.range n).any (fun j => edits p n j s)=false := by
    rw [List.any_eq_false]
    intro j a
    rw [edits,if_neg (h j (List.mem_range.mp a))]
    decide
  rw [board,z,Bool.xor_false]

theorem picked (e : i<n) (a : edge n i≤s) (l : s<fromSite n i+15) :
    board p n s=(stock s ^^ edits p n i s) := by
  have m : (List.range n).any (fun j => edits p n j s)=true ↔ edits p n i s=true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,r,h⟩
      by_cases b : i=j
      · rwa [b]
      have k : inside (fromSite n j) s := by
        apply Classical.byContradiction;intro z
        rw [edits,if_neg z] at h
        contradiction
      unfold inside at k
      rcases Nat.lt_or_gt_of_ne b with y|y
      · have := sep n y;unfold pitch at *;omega
      have := sep n y
      unfold edge at *
      omega
    exact fun h => ⟨i,List.mem_range.mpr e,h⟩
  rw [board,Bool.eq_iff_iff.mpr m]

theorem same (e : i<n) (a : edge n i≤s) :
    board p n s=localRow p n i s := by
  rw [localRow]
  split
  · rename_i b
    rw [picked e a (by omega),edits,if_neg (by unfold inside;omega),Bool.xor_false]
  rfl

theorem slot (e : i<n) (p : Data) :
    Has (board p n) (fromSite n i) 15 (load (p i).1 (p i).2) := by
  intro j l
  rw [picked e (by unfold edge pitch;omega) (by omega),edits,if_pos (by unfold inside;omega),
      show (fromSite n i+↑j-fromSite n i).toNat=j by omega]
  simp

theorem initial (e : i<n) (p : Data) :
    Start (localRow p n i) (fromSite n i) (p i).1 (p i).2 := by
  apply Held.given
  · intro s h
    rw [localRow,if_pos h]
    exact cycle (by have := phase n i;omega)
  · intro j h
    rw [localRow,if_neg (by omega)]
    exact slot e p j h
  cases (p i).1 <;> cases (p i).2 <;> decide

theorem insideRead (e : i<n) (p : Data) :
    board p n (fromSite n i+9)=(!(p i).1) ∧ board p n (fromSite n i+13)=(p i).2 := by
  have a : board p n (fromSite n i+9)=(load (p i).1 (p i).2).testBit 9 :=
    (slot e p 9 (by decide)).symm
  have b : board p n (fromSite n i+13)=(load (p i).1 (p i).2).testBit 13 :=
    (slot e p 13 (by decide)).symm
  rw [a,b]
  cases (p i).1 <;> cases (p i).2 <;> decide

theorem common (p r : Data) (n : Nat)
    (h : ∀j<n,s≠fromSite n j+9 ∧ s≠fromSite n j+13) :
    board p n s=board r n s := by
  by_cases no : ∀j<n,¬inside (fromSite n j) s
  · rw [outside no,outside no]
  simp only [Classical.not_forall,Classical.not_not] at no
  obtain ⟨j,l,a⟩ := no
  obtain ⟨x,y⟩ := h j l
  have v : edge n j≤s := by unfold inside at a;unfold edge pitch;omega
  have k := a.2
  rw [picked l v k,picked l v k,edits,edits,if_pos a,if_pos a]
  have w : ∀(b c f g : Bool)(i : Fin 15),i.val≠9 → i.val≠13 →
      (load b c).testBit i.val=(load f g).testBit i.val := by decide +kernel
  unfold inside at a
  rw [w (p j).1 (p j).2 (r j).1 (r j).2
    ⟨(s-fromSite n j).toNat,by omega⟩ (by simp;omega) (by simp;omega)]

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
