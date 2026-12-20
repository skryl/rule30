import Rule30.GridRevisitVisitPairLoad
import Rule30.GridRevisitVisitClock

/-!
An arbitrary western tape evolves together with both writable data cells. Every return is unitriangular on that tape. The finite command and data block returns after sixteen instructions while the western action has unbounded order.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace PairRegister
open Ruler (frame)
open Arithmetic (iterate)
variable {x : Row} {n : Nat}

def delayed (k : Nat) (v : Data) (t : Nat) : Transform :=
  fun s => contents (frame (attach k v s) t)

theorem ordered (k : Nat) (v : Data) (t : Nat) : Unitriangular (delayed k v t) := by
  intro s u i e
  let a := attach k v s
  let b := attach k v u
  have h : ∀ z : Int, -40-(i:Int) < z → a z=b z := by
    intro z l
    unfold a b attach
    by_cases q : z≤ -40
    · rw [e (-z-40).toNat (by omega)]
    rw [if_neg q,if_neg q]
  have z : ∀ t : Nat,∀ j : Int,-40-(i:Int)<j → frame a t j=frame b t j := by
    intro m
    induction m with
    | zero => rw [Ruler.origin,Ruler.origin];exact h
    | succ m ih =>
      intro j l
      rw [Three.drift,Three.drift,ih _ l,ih _ (by omega),ih _ (by omega)]
  induction t with
  | zero =>
    rw [delayed,delayed,Ruler.origin,Ruler.origin,readBack,readBack]
  | succ t ih =>
    let j : Int := -40-(i:Int)
    change (frame a (t+1) j ^^ frame b (t+1) j)=_
    rw [Three.drift,Three.drift,z t (j+1) (by omega),z t (j+2) (by omega)]
    have f : ∀p q r : Bool, ((p ^^ r) ^^ (q ^^ r))=(p ^^ q) := by decide
    rw [f]
    exact ih

theorem reach (h : End (Three.western x) n) (t : Nat) :
    End (Three.western (frame x t)) (n+2*t) := by
  induction t with
  | zero => simpa only [Ruler.origin,Nat.mul_zero,Nat.add_zero]
  | succ t ih =>
    rw [Three.western_next,show n+2*(t+1)=n+2*t+2 by omega]
    exact ih.next _

def peak (k : Nat) (v : Data) : Nat :=
  if v.2 then 39 else if v.1 then 38 else if k%8≥4 then 37
  else if k%8≥2 then 35 else if k%8=1 then 33 else 32

theorem first (k : Nat) (v : Data) :
    End (Three.western (attach k v Odometer.blank)) (peak k v) := by
  have f : ∀i : Fin 8,∀b c : Bool,
      let a := Three.western (attach i (b,c) Odometer.blank)
      let r := peak i (b,c)
      a r=true ∧ ∀j : Fin 40, r<j.val → a j=false := by decide +kernel
  have a : attach (k%8) v Odometer.blank=attach k v Odometer.blank := by
    funext z
    unfold attach Three.compact
    rw [Three.modWord]
  have b : peak (k%8) v=peak k v := by simp [peak]
  have d := f ⟨k%8,by omega⟩ v.1 v.2
  dsimp only at d
  rw [a,b] at d
  refine ⟨d.1,?_⟩
  intro j l
  by_cases u : j<40
  · exact d.2 ⟨j,u⟩ l
  rw [Three.western,attach,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  rfl

def rotate (k : Nat) (v : Data) := delayed k v 1572864

theorem turns (k : Nat) (v : Data) (a : Nat) (s : Tape) :
    frame (attach k v s) (1572864*a)=attach k v (iterate (rotate k v) a s) := by
  induction a with
  | zero => rw [Nat.mul_zero,Ruler.origin];rfl
  | succ a ih =>
    rw [Nat.mul_succ,Ruler.add,ih]
    rw [iterate]
    have z := (loaded k v (iterate (rotate k v) a s)).same.rebuild
    exact z

def timer (k : Nat) (v : Data) : Odometer.Clock where
  step := rotate k v
  lawful := ordered _ _ _
  bound := fun d => peak k v+3145728*2^d-40
  live := by
    intro d
    have l := Nat.two_pow_pos d
    have g := (reach (first k v) (1572864*2^d)).1
    rw [turns,Three.western,attach,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show (-(-↑(peak k v+2*(1572864*2^d):Nat):Int)-40).toNat=peak k v+3145728*2^d-40 by omega] at g
    exact g

private theorem decode (c : Odometer.Clock) (d : Transform)
    (h : Unitriangular d) (n a : Nat) :
    c.decode d (d (iterate c.step a Odometer.blank)) n=a%2^n :=
  c.read h _ n a (fun _ _ => rfl)

theorem carry (k : Nat) (v : Data) (a n t : Nat) :
    let x := attach k v Odometer.blank
    (timer k v).decode (delayed k v t) (contents (frame x (1572864*a+t))) n=a%2^n := by
  dsimp only
  rw [Ruler.add,turns]
  have h := decode (timer k v) (delayed k v t) (ordered _ _ _) n a
  simp only [timer] at h ⊢
  exact h

end PairRegister

end Rule30.Grid.Revisit.Visit
