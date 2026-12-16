import Rule30.QueueDialDawnDual

/-! One probe for each plateau, with independent timing error. Zero error uses a fixed clock and requires no error table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

structure Shift where
  value : Nat → Nat → Bool → Nat
  bound : ∀n k e,value n k e≤n+28

def exactTime : Shift := ⟨fun _ _ _ => 0,fun _ _ _ => Nat.zero_le _⟩
def sample (a : Shift) (x : Nat → Bool) (n t h k : Nat) (e : Bool) :=
  listen x (Glide.next t k) h e (a.value n k e)

def choice (a : Shift) (x : Nat → Bool) (n t h k : Nat) (b : Bool) :=
  (∀j<k,∀e,sample a x n t h j e=false) ∧ sample a x n t h k b=true

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem picked (b : Bool) (v : Word) (g : mask w=false) (y : flow p w n=b::v)
    (a : Shift) (k : Nat) (c : Bool) :
    choice a (trace p w) n (pulse p w n) (front w n) k c ↔ k=count w n ∧ c=b := by
  have f (i : Nat) (l : i<count w n) (e : Bool) :
      sample a (trace p w) n (pulse p w n) (front w n) i e=false :=
    quiet p w n b v g y i l e _ (a.bound _ _ _)
  have m (e : Bool) :
      sample a (trace p w) n (pulse p w n) (front w n) (count w n) e=(b==e) :=
    active p w n b v g y e _ (a.bound _ _ _)
  constructor
  · rintro ⟨h,j⟩
    rcases Nat.lt_trichotomy k (count w n) with r|r|r
    · rw [f _ r c] at j;exact False.elim (Bool.false_ne_true j)
    · rw [r,m,beq_iff_eq] at j;exact ⟨r,j.symm⟩
    have z := h _ r b
    rw [m,beq_self_eq_true] at z
    exact False.elim (Bool.false_ne_true z.symm)
  rintro ⟨rfl,rfl⟩;exact ⟨f,by rw [m,beq_self_eq_true]⟩

theorem shift : hop (Glide.next (pulse p w n) (count w n))=mark p w n (first w (n+1)) := by
  have f := far w n
  have g := enough w n
  rw [arrived,carry _ _ _ _ (by omega),first]

theorem room (k : Nat) :
    Glide.next (pulse p w n) k+front w n*6+(n+28)<Glide.next (pulse p w n) (k+1) := by
  have f := far w n
  have l : n<first w n+k := by omega
  rw [Glide.next,along,carry _ _ _ _ l]
  have a := inside p w n _ l
  have h := slack w n
  unfold mark at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
