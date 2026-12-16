import Rule30.PentaTollBinary

/-! An arbitrary prefix of literal queries can precede the
current contact. The query itself is a single cell. Even if
it is toggled, the table to apply and all later inputs survive. -/
namespace Rule30.Penta.Toll.Binary
open Rule30.Two.Feedback hiding period
open Five (Device)
open Recurrent (toggle)
set_option Elab.async false
variable {x y : Row} {d : Bool} {a : Op} {w : List Op}

def At (w : List Op) (x y : Row) (d : Bool) :=
  (make w).Live x y (state d)

theorem At.query (h : At (a::w) x y d) :
    x (-1)=a.1 ∧ At (flip a::w) (toggle x (-1)) y d ∧
    x 3=d ∧ x 5=(!d) ∧ run x 39 (-15)=(!a.1) ∧ run x 39 (-14)=a.1 ∧
    run x 39 (-11)=(a.1==d) := by
  have q : (use a (make w)).Live x y (state d) := h
  obtain ⟨b,r⟩ := Device.Live.front q
  obtain ⟨j,k⟩ := register h
  have t := q.split.2
  have e := packet (b:=a.1) (d:=d) t
  exact ⟨b,r,j,k,e⟩

theorem At.next (h : At (a::w) x y d) :
    At w (Recurrent.frame x 13) y (value d a) := by
  have q : (use a (make w)).Live x y (state d) := h
  have b := q.split.2.split.2
  rw [Device.apply_map,Device.cost_map,show (Device.ask a.1).cost=3 by rfl,
    ←Recurrent.frame_add] at b
  change (make w).Live _ y (gateMap a.2 (Five.act a.1 (state d))) at b
  rw [gateMap,decoded] at b
  exact b

theorem At.suffix (u : List Op) (h : At (u++w) x y d) :
    At w (Recurrent.frame x (13*u.length)) y (u.foldl value d) := by
  induction u generalizing d x with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Recurrent.frame_zero]
    exact h
  | cons a u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,Recurrent.frame_add]
    exact ih h.next

theorem At.endSlot (h : At w x y d) :
    Five.Held (Recurrent.frame x (13*w.length+12)) y (state (w.foldl value d)) := by
  have q := (make w).run h
  rw [process,show (make w).tape.length=13*w.length+12 from cost w] at q
  exact q

theorem At.test (h : At (a::w) x y d) :
    run x 169 (-75)=value d a ∧ run x 169 (-73)=(!value d a) :=
  register (x:=Recurrent.frame x 13) (d:=value d a) h.next

end Rule30.Penta.Toll.Binary
