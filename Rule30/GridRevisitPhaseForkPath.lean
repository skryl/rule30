import Rule30.GridRevisitPhaseForkTable
import Rule30.HiddenFollowPhaseTapCore

/-!
A fork record has a fixed width, phase shift, and normalized delay.
The content determines where an armed pulse goes. The other two
incoming pulses leave it with their identity intact.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork
open HiddenFollow.Phase HiddenTile
open HiddenTile.Fir (view)
open Bridge (Arrival)
open Ruler (frame)

def Verified := ∀ b : Tile, ∀ s : State, ∃ token : Nat, b.accepts s token=true

namespace Tile

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4000

theorem cycle (b : Tile) : ∀ p : Fin 34,
    b.slab p.val<2^b.width ∧ eff (b.slab p.val)=pair (p.val+b.shift) ∧
    ∀ q : Fin 4, eff q.val=pair p.val →
      tick (2^b.width*q.val+b.slab p.val)%2^b.width=b.slab (p.val+1) := by
  cases b <;> decide +kernel

theorem parts (b : Tile) (p : Nat) :
    b.slab p<2^b.width ∧ eff (b.slab p)=pair (p+b.shift) ∧
    ∀ q : Fin 4, eff q.val=pair p →
      tick (2^b.width*q.val+b.slab p)%2^b.width=b.slab (p+1) := by
  have e := cycle b ⟨p%34,by omega⟩
  dsimp only [slab,pair] at e ⊢
  rwa [Nat.mod_mod,show (p%34+b.shift)%34=(p+b.shift)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at e

variable {x : Row} {j : Int} {p t : Nat} {b : Tile} {s : State}

theorem phase (b : Tile) (s : State) :
    (s.phase+b.shift+b.duration s)%34=(b.next s).phase%34 := by
  cases b <;> cases s <;> decide

theorem wait (h : Strip x (j-↑b.width) b.width (b.slab p))
    (q : ∀ i<t, Border (frame x i) j (p+i)) :
    Strip (frame x t) (j-↑b.width) b.width (b.slab (p+t)) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    obtain ⟨v,f,e⟩ := (q t (by omega)).small
    have z := Pace.join (ih (fun i l => q i (by omega))) f (b.parts (p+t)).1
    exact z.next.trim (by omega) ((b.parts (p+t)).2.2 v e)

theorem send (g : Verified) (h : Arrival x j p s t)
    (r : Strip x (j-↑b.width) b.width (b.slab p)) :
    Arrival x (j-↑b.width) (p+b.shift) (b.next s) (t+b.duration s) := by
  obtain ⟨token,e⟩ := g b s
  rw [accepts,Bool.and_eq_true] at e
  have y := wait r h.1
  rw [slab,h.2.2] at y
  have f : Packet.Has (view (frame x t) (j-↑b.width)) 0 (b.width+s.width) (b.seed s) := by
    have w := Pace.join y h.2.1 (b.parts s.phase).1
    intro i l
    rw [view,Int.zero_add]
    exact (w i l).symm
  obtain ⟨u,v⟩ := (Seven.begin f).advance e.2
  rw [Tap.plane,←Ruler.add] at u
  have a := h.2.2
  refine ⟨?_,?_,by rw [←b.phase];omega⟩
  · intro i l
    by_cases m : i<t
    · have z := wait (t:=i) r (fun k l' => h.1 k (by omega))
      have lb : 2≤b.width := by cases b <;> decide
      rw [show p+b.shift+i=p+i+b.shift by omega]
      exact ⟨_,fun k d => z k (by omega),(b.parts (p+i)).2.1⟩
    refine ⟨Packet.evolve (b.seed s) (i-t),?_,?_⟩
    · intro k d
      have y' := v (i-t) (by omega) k d
      rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega)] at y'
      exact y'
    rw [cleared (t:=i-t) e.1 (by omega),pair,pair,
      show (s.phase+b.shift+(i-t))%34=(p+b.shift+i)%34 by omega]
  intro i l
  have z := u i l
  rw [Int.zero_add] at z
  exact z.symm

end Tile

def width : List Tile → Nat
  | [] => 0
  | b::v => b.width + width v

def shift : List Tile → Nat
  | [] => 0
  | b::v => b.shift + shift v

def bits : List Tile → Nat → Nat
  | [], _ => 0
  | b::v, p => 2^(width v)*b.slab p + bits v (p+b.shift)

def result : List Tile → State → State
  | [], s => s
  | b::v, s => result v (b.next s)

def duration : List Tile → State → Nat
  | [], _ => 0
  | b::v, s => b.duration s + duration v (b.next s)

theorem fits (v : List Tile) (p : Nat) : bits v p<2^(width v) := by
  induction v generalizing p with
  | nil => simp [bits,width]
  | cons b v ih =>
    rw [bits,width,Nat.add_comm b.width,Nat.pow_add]
    have z := Nat.mul_le_mul_left (2^(width v)) (b.parts p).1
    rw [Nat.mul_succ] at z
    have e := ih (p+b.shift)
    omega

theorem travel (g : Verified) {x : Row} {j : Int} {p t : Nat} {s : State} {v : List Tile}
    (h : Arrival x j p s t) (w : Strip x (j-↑(width v)) (width v) (bits v p)) :
    Arrival x (j-↑(width v)) (p+shift v) (result v s) (t+duration v s) := by
  induction v generalizing j p s t with
  | nil => simpa [width,shift,result,duration]
  | cons b v ih =>
    rw [width,bits] at w
    have east : Strip x (j-↑b.width) b.width (b.slab p) := by
      intro i l
      have z := w (width v+i) (by omega)
      rwa [Nat.testBit_two_pow_mul_add _ (fits v (p+b.shift)),if_neg (by omega),
        show width v+i-width v=i by omega,
        show j-↑(b.width+width v:Nat)+↑(width v+i:Nat)=j-↑b.width+↑i by omega] at z
    have west : Strip x (j-↑b.width-↑(width v)) (width v) (bits v (p+b.shift)) := by
      intro i l
      have z := w i (by omega)
      rwa [Nat.testBit_two_pow_mul_add _ (fits v (p+b.shift)),if_pos l,
        show j-↑(b.width+width v:Nat)=j-↑b.width-↑(width v) by omega] at z
    rw [width,shift,result,duration,show j-↑(b.width+width v:Nat)=j-↑b.width-↑(width v) by omega,
      ←Nat.add_assoc,←Nat.add_assoc]
    exact ih (Tile.send g h east) west

end Rule30.Grid.Revisit.PhaseCounter.Fork
