import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTally

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every initial row cell is a constant or an uncomplemented input literal.
The width is linear in the total unary weight and the sum of four raised
to the binary conjunction depths.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

def width (w : Code α) := Weight.width (script (fun _ => false) w)
def fee (w : Code α) := Weight.cost (script (fun _ => false) w)
def gates (u : Program α) := (u.map fun t => (4:Nat)^Rule30.Two.Barrington.rank t.1).sum
def work (u : Program α) := 29*gates u + capacity u

theorem fixed (a : α → Bool) (w : Code α) :
    Weight.width (script a w)=width w ∧ Weight.cost (script a w)=fee w := by
  have c (l : Letter α) :
      (resolve a l).width=(resolve (fun _ => false) l).width ∧
      (resolve a l).cost=(resolve (fun _ => false) l).cost := by
    cases l <;> exact ⟨rfl,rfl⟩
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons l w ih =>
    change (resolve a l).width + Weight.width (script a w) =
        (resolve (fun _ => false) l).width + width w ∧
      (resolve a l).cost + Weight.cost (script a w) =
        (resolve (fun _ => false) l).cost + fee w
    rw [(c l).1,(c l).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem area (w : Code α) : width w≤12940*w.length ∧ fee w≤762*w.length := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons l w ih =>
    let p := resolve (fun _ => false) l
    have h : p.width≤12940 ∧ p.cost≤762 := by
      cases p <;> simp [Weight.Op.width,Weight.Op.cost]
    change p.width+width w≤12940*(w.length+1) ∧ p.cost+fee w≤762*(w.length+1)
    omega

theorem length (u : Program α) : (code u).length≤work u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons t u ih =>
    have a := Positive.bound t.1 .a true
    have b := Positive.bound t.1 Cycle.a.rev true
    have h : work (t::u)=29*4^Rule30.Two.Barrington.rank t.1+t.2+work u := by
      change 29*(4^Rule30.Two.Barrington.rank t.1+gates u)+(t.2+capacity u)=_
      unfold work
      omega
    rw [h,code,List.flatMap_cons,←code,List.length_append]
    simp only [compile,List.length_append,sequence,List.length_map,credit,List.length_replicate,
      Positive.plan,restore]
    omega

theorem estimates (u : Program α) :
    width (code u)≤12940*work u ∧ fee (code u)≤762*work u ∧ capacity u≤work u := by
  have h := area (code u)
  have g := length u
  exact ⟨by omega,by omega,by unfold work;omega⟩

private theorem wires (w : Code α) (u v : List Weight.Op) (z : Int) :
    ∃ p : Positive.Pin α, ∀ a,Weight.board (u++(script a w++v)) z=Positive.load a p := by
  induction w generalizing u with
  | nil =>
    cases h : Weight.board (u++v) z
    · exact ⟨.z,fun _ => h⟩
    · exact ⟨.o,fun _ => h⟩
  | cons l w ih =>
    have next (p : Weight.Op) :
        ∃q : Positive.Pin α,∀a,Weight.board (u++p::(script a w++v)) z=Positive.load a q := by
      simpa only [List.append_assoc,List.singleton_append] using ih (u++[p])
    cases l with
    | fixed p => exact next p
    | query p =>
      by_cases h : z= -↑(36+Weight.width u+6555:Nat)
      · exact ⟨p,fun a => h.symm ▸ Weight.port u (script a w++v) (Positive.load a p)⟩
      obtain ⟨q,d⟩ := next (.pin false)
      refine ⟨q,fun a => ?_⟩
      change Weight.board (u++Weight.Op.pin (Positive.load a p)::(script a w++v)) z=_
      rw [Weight.only_port,if_neg h,d]

def board (a : α → Bool) (u : Program α) := Weight.board (script a (code u)++[.read])

theorem projection (u : Program α) (z : Int) :
    ∃ p : Positive.Pin α, ∀ a,board a u z=Positive.load a p :=
  wires (code u) [] [.read] z

theorem outside (a : α → Bool) (u : Program α) (z : Int)
    (h : z≤ -↑(8948+width (code u):Nat) ∨ 0<z) : board a u z=false := by
  apply Weight.outside
  have e : Weight.width (script a (code u)++[.read])=width (code u)+8912 := by
    rw [←(fixed a (code u)).1]
    generalize script a (code u)=v
    induction v with
    | nil => rfl
    | cons p v ih =>
      change p.width+Weight.width (v++[.read])=p.width+Weight.width v+8912
      rw [ih,Nat.add_assoc]
  rw [e]
  omega

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
