import Rule30.PulseBand
import Rule30.PulseFlipCuts

/-!
Prepare the command stream. An OR instruction occupies 991 sites. A NOT
instruction occupies 1477. Each earlier site is determined by the desired next value and
the already prepared sites to its right. The running signal never
appears in this recursion.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

abbrev Code := Option Bool
abbrev Program := Nat → Code

def extra : Code → Nat
  | none => 486
  | some _ => 0

def ticks : Code → Nat
  | none => 1170
  | some _ => 780

def width (c : Code) := 991+extra c
def ref : Code → Nat
  | none => flipTWord
  | some _ => approachWord

def ticket : Code → Nat
  | none => flipTWord
  | some false => keepTWord
  | some true => setTWord

def address (j : Int) := (-2458-j).toNat
def place (d : Nat) : Int := -2458-↑d

theorem address_place (d : Nat) : address (place d)=d := by unfold address place;omega
theorem place_address {j : Int} (h : j< -2457) : place (address j)=j := by unfold address place;omega

def material (p : Program) (i d : Nat) : Bool :=
  if h : d<width (p i) then (ticket (p i)).testBit (2292+extra (p i)-d)
  else material p (i+1) (d-width (p i)) ^^ frame (fun j =>
    if j< -3448-↑(extra (p i)) then
      if _h : address j<d then material p i (address j) else false
    else packedRow 0 (ref (p i)) (j+↑(extra (p i)))) (ticks (p i)) (place d)
termination_by d
decreasing_by all_goals unfold width at * <;> omega

def fill (p : Program) (i : Nat) : Row := fun j =>
  if j< -3448-↑(extra (p i)) then material p i (address j) else packedRow 0 (ref (p i)) (j+↑(extra (p i)))

variable {x y : Row} {p : Program} {i d : Nat} {j : Int}

theorem unique (h : ∀ k, j<k → x k=y k) (n : Nat) :
    (frame x n j ^^ frame y n j)=(x j ^^ y j) := by
  induction n with
  | zero => rw [origin,origin]
  | succ n ih =>
    have next (k : Int) (z : j<k) : frame x n k=frame y n k :=
      light_cone (fun _ lo _ => h _ (by omega))
    rw [add,add,tick,tick,next (j+1) (by omega),next (j+2) (by omega),
      show ∀ a b c : Bool, (a ^^ c ^^ (b ^^ c))=(a ^^ b) by decide,ih]

theorem inverse (hd : width (p i)≤d) :
    frame (fill p i) (ticks (p i)) (place d)=material p (i+1) (d-width (p i)) := by
  let z : Row := fun j =>
    if j< -3448-↑(extra (p i)) then
      if _h : address j<d then material p i (address j) else false
    else packedRow 0 (ref (p i)) (j+↑(extra (p i)))
  have u : ∀ k, place d<k → fill p i k=z k := by
    intro k hk
    unfold fill z
    split
    · rw [dif_pos (by unfold address;unfold place at hk;omega)]
    rfl
  have a := unique u (ticks (p i))
  have low : place d< -3448-↑(extra (p i)) := by unfold place;unfold width at hd;omega
  have b : z (place d)=false := by simp [z,low,address_place]
  have v : fill p i (place d)=material p i d := by simp [fill,low,address_place]
  rw [v,b,Bool.xor_false] at a
  have w : material p i d=(material p (i+1) (d-width (p i)) ^^ frame z (ticks (p i)) (place d)) := by
    rw [material,dif_neg (by omega)]
  rw [w] at a
  exact (show ∀ u v x : Bool, (u ^^ x)=(v ^^ x) → u=v by decide) _ _ _ a

theorem preloaded
    (h : ∀ k : Int, k< -3448-↑(extra (p i)) → y k=material p i (address k))
    (e : SharedAs (ref (p i)) (shift y (-↑(extra (p i)))) 0 (ticks (p i)))
    (lo : j< -3448-↑(extra (p i))) :
    frame y (ticks (p i)) j=material p (i+1) (address (j+↑(width (p i)))) := by
  let g := extra (p i)
  have same (t : Nat) (le : t≤ticks (p i)) (k : Int) (lt : k< -3448-↑g) :
      frame y t k=frame (fill p i) t k := by
    induction t generalizing k with
    | zero => rw [origin,origin,h _ lt,fill,if_pos lt]
    | succ t ih =>
      have near (s : Int) (u : s≤ -3447-↑g) :
          frame y t s=frame (fill p i) t s := by
        by_cases l : s< -3448-↑g
        · exact ih (by omega) _ l
        have m := e t (by omega) (s+3448+↑g).toNat (by omega)
        rw [Nat.zero_add,move,shift,
            show (-3448:Int)+↑(s+3448+↑g).toNat+ -↑(extra (p i))=s by unfold g at *;omega] at m
        have z := (fromRow 0 (ref (p i))).after t (1302+(s+3448+↑g).toNat)
        rw [show -4750-(↑(0:Nat):Int)+↑(1302+(s+3448+↑g).toNat:Nat)=s+g by omega] at z
        rw [m,← z,← shift_frame]
        apply light_cone
        intro r a _
        rw [fill,if_neg (by unfold g at l;omega)]
      rw [add,add,tick,tick,near _ (by omega),near _ (by omega),near _ (by omega)]
  have z := inverse (p:=p) (i:=i) (d:=address j) (by unfold address width;omega)
  rw [place_address (by omega),
      show address j-width (p i)=address (j+↑(width (p i))) by unfold address;omega] at z
  exact (same _ (by omega) _ lo).trans z

end Rule30.Rotor.Front.Pulse
