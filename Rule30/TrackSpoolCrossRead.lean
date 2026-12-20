import Rule30.TrackSpoolCrossOrbit

/-!
Two physical cells supply the incoming and outgoing parity at each
lane. All of the following repeated ten-cell blocks carry three
independent vacancy flags, padding and the outgoing phase complement.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {x : Row} {s r : Nat} {z : Int} {b p : Bool} {bs : Word}

theorem length (x : Row) (s : Nat) (z : Int) (m : Nat) : (view x s z m).length=m := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [view,List.length_cons,ih]

theorem parts (h : Live x s z p r (b::bs)) :
    view x s (start z r) 35=localWord p b ∧
    view x s (point z r) (10*r)=fill (display p b) r := by
  have u := (pass h).2
  obtain ⟨a,t⟩ := bounds (border x s z 12) p b r
  rw [show pitch r=jump r+(35+10*r) by unfold pitch jump;omega,collect] at u
  have f := (List.append_inj u (by rw [length,a])).2
  rw [collect] at f
  exact List.append_inj f (by rw [length,t])

theorem wires (h : Live x s z p r (b::bs)) :
    raw x s (start z r)=p ∧ raw x s (start z r-2)=next p b := by
  have f := (parts h).1
  have a := look x s (start z r) 35 0 (by decide)
  have c := look x s (start z r) 35 2 (by decide)
  rw [f,localWord,(select p b).2.2] at a
  rw [f,localWord,(select p b).2.1] at c
  exact ⟨by simpa using a.symm,Option.some.inj c.symm⟩

def tag (z : Int) (r i k : Nat) := point z r-↑(10*i+k)

theorem panel {i : Nat} (h : Live x s z p r (b::bs)) (l : i<r) (k : Nat) (u : k<10) :
    (display p b)[k]?=some (raw x s (tag z r i k)) := by
  have v := look x s (point z r) (10*r) (10*i+k) (by omega)
  rw [(parts h).2] at v
  have shift (j m : Nat) (a : j<m) :
      (fill (display p b) m)[10*j+k]?=(display p b)[k]? := by
    induction m generalizing j with
    | zero => omega
    | succ m ih =>
      have d : (display p b).length=10 := rfl
      rw [fill]
      cases j with
      | zero => rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [d];exact u)]
      | succ j =>
        rw [List.getElem?_append_right (by rw [d];omega),d,
          show 10*(j+1)+k-10=10*j+k by omega,ih _ (by omega)]
  rw [shift i r l] at v
  exact v

def tap (z : Int) (r m : Nat) := start (z-↑(pitch r*(m-1))) r-2

theorem last (h : Live x s z p r bs) (u : bs≠[]) (n : Nat) :
    raw x s (tap z r bs.length)=(Depth.scan n p bs).1 := by
  induction bs generalizing z p with
  | nil => contradiction
  | cons b bs ih =>
    by_cases a : bs=[]
    · subst bs
      rw [tap,List.length_cons,List.length_nil,Nat.sub_self,Nat.mul_zero,
        Int.natCast_zero,Int.sub_zero,(wires h).2,Depth.scan,Depth.scan];rfl
    have e : tap z r (b::bs).length=tap (lower z r) r bs.length := by
      have l : 0<bs.length := List.length_pos_iff.mpr a
      rw [tap,tap,List.length_cons,Nat.add_sub_cancel,
        show pitch r*bs.length=pitch r*(bs.length-1)+pitch r by
          conv => lhs; rw [show bs.length=bs.length-1+1 by omega]
          rw [Nat.mul_succ]]
      unfold lower
      rw [Int.natCast_add,show z-(↑(pitch r*(bs.length-1))+↑(pitch r))=
        z-↑(pitch r)-↑(pitch r*(bs.length-1)) by omega]
    rw [e,ih (pass h).1 a,Depth.scan];rfl

theorem parity {d : Nat} (h : Front.East x z) (f : Fits x z r bs)
    (l : pitch r*bs.length≤d) (u : bs≠[]) :
    raw x (time d) (tap z r bs.length)=decide (bs.count false%2=0) := by
  rw [last (activate h f l) u 0,Depth.carry]
  by_cases a : bs.count false%2=0
  · rw [decide_eq_true a,decide_eq_false (by omega)];rfl
  rw [decide_eq_false a,decide_eq_true (by omega)];rfl

end Rule30.TrackSpool.Cross
