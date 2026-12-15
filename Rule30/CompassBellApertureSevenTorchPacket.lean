import Rule30.CompassBellApertureSevenTorchPull

/-!
A packet is built on the bare ether by two fixed operations. To
prepend a bit, take 56 or 140 predecessors and write the next launch
cell. No detector, count target or selector enters the construction.
-/
namespace Rule30.Watched.Control.Seven.Edge.Torch
open Rotor (site cost length Loaded)
open FeedRail

def upper (j : Nat) : Int := 15*j-12
def lower (r : Nat) (cs : List Bool) : Int := 15*r-18*cost cs
def remaining (r : Nat) (cs : List Bool) := r+2*cs.length

def packet (r : Nat) : List Bool → Row
  | [] => wall 0
  | b::cs =>
    let j := remaining r cs
    Rotor.act j b (pull (length b) (upper j) (packet r cs))

theorem period (b : Bool) : length b%7=0 := by cases b <;> decide
theorem positive (b : Bool) : 55<length b := by cases b <;> decide

theorem etherPacket (r : Nat) (cs : List Bool) (b : Bool) :
    Outside (packet r cs) 0 (lower r cs) (upper (remaining r cs)) →
    Outside (packet r cs) (length b) (lower r cs) (upper (remaining r cs)) := by
  have a : wall (length b)=wall 0 := by funext i;rw [wall,wall,period]
  exact fun h => ⟨by rw [a];exact h.lower,by rw [a];exact h.upper⟩

theorem finite (r : Nat) (cs : List Bool) :
    Outside (packet r cs) 0 (lower r cs) (upper (remaining r cs)) := by
  induction cs with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons b cs ih =>
    have h := (etherPacket r cs b ih).back.2 0 (Nat.zero_le _)
    rw [run] at h
    rw [packet]
    constructor
    · intro i l
      have w : i≠site (remaining r cs) := by unfold site remaining;unfold lower at l;omega
      have z := h.lower i (by rw [lower,cost] at l;unfold lower;omega)
      cases b <;> simp [Rotor.act,flip,w,z]
    intro i u
    have a : upper (remaining r (b::cs))=site (remaining r cs) := by
      unfold upper site remaining;simp;omega
    have w : i≠site (remaining r cs) := by omega
    have z := h.upper i (by unfold upper remaining at *;simp only [List.length_cons] at u;omega)
    cases b <;> simp [Rotor.act,flip,w,z]

theorem exchange (j : Nat) (b : Bool) (x y : Row) :
    mix 0 x (Rotor.act j b y)=mix 0 (Rotor.act j b x) y := by
  cases b
  · rfl
  funext i
  by_cases u : i=site j
  · simp [mix,Rotor.act,flip,u]
  simp [mix,Rotor.act,flip,u]

theorem quietFront {s : Row} {j : Nat} (h : Loaded s (j+2)) (b : Bool) :
    ambient (Rotor.act j b s) (length b) (upper j) := by
  let m := 15*j+length b
  obtain ⟨x,u,v⟩ := h.replace m
  have p : ∀ i : Int,i≤m → Rotor.act j b s i=shift (15*j) (row (Rotor.piece b x)) i := by
    intro i l
    rw [←Rotor.rearrange]
    cases b <;> simp [Rotor.act,flip,v i l]
  obtain ⟨_,_,g⟩ := Rotor.both u 0 b
  rw [Rotor.rearrange,Nat.mul_zero,shift_zero] at g
  have e : Stable (row (Rotor.piece b x)) := fun _ t => Seven.left _ _ t
  intro d l i a
  unfold upper at a
  rw [cone p d _ (by unfold m;omega),moved,shift,
    Duet.Loop.naturalLeft e (fun k q => g.silent k (by omega)) _ (by omega),
    wall,wall,show (i-↑(15*j:Nat))%15=i%15 by omega]

end Rule30.Watched.Control.Seven.Edge.Torch
