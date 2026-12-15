import Rule30.HiddenTileIvyCurtain

/-! Track the extra packet cells that survive a collapsing map.
Their western continuation is exactly the same as for an
ordinary eight-cell Five packet. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Two.Feedback Two.Feedback.Control
open Recurrent Packet Plan.Packed Stride Routing Routing.Op

structure Stored (x y : Row) (n a : Nat) : Prop where
  base : LeftEq x y
  word : Has x 0 n a

def check (w b : Nat) : List Nat → Dense.Steps → Nat → Nat → Bool
  | [],[],n,a => decide (w≤n) && agree w a b
  | q::qs,(m,p)::ps,n,a =>
    let z := join 1 19 q a
    let u := evolve z 13
    let d := Stride.parse p
    (elapsed d == 13) && checkSteps u m (19+n) z d && check w b qs ps m u
  | _,_,_,_ => false

variable {x y : Row} {qs : List Nat} {ps : Dense.Steps} {n a w b : Nat}

theorem Stored.route (u : qs.all Dense.safe=true)
    (h : Stored x (Dense.load qs y) n a)
    (ok : check w b qs ps n a=true) : Stored (frame x qs.length) y w b := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,frame_zero]
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨h.base,h.word.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨f,g⟩ := readied (Dense.shielded u.1) h.base
      have z : Has x (-19) 19 q := f
      have t := sound (z.append h.word) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (frame x 1) (Dense.load qs y) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      have j : Has (frame x 1) 0 m (evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [t _ hi,frame]
        congr 1
        omega
      rw [List.length_cons,Nat.add_comm,frame_add]
      exact ih u.2 ⟨e,j⟩ ok.2

theorem Stored.packet (h : Stored x y n a) (s : Five.State)
    (z : 8≤n) (l : agree 8 a (Five.packet s)=true) :
    Five.Held x y s := ⟨h.base,h.word.replace z l⟩

end Rule30.HiddenTile.Ivy.Bud
