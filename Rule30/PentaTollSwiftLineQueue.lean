import Rule30.PentaTollSwiftLine
import Rule30.PentaTollSwiftQueue

/-! The word affects the position of the preload only. Every output
has the same fixed return map, including for an empty initial word. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
open Eye (record merge)
set_option Elab.async false
variable {α : Type} {c : Code α} {w : List α} {incoming outgoing : Nat → Bool}

theorem Line.preload (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true) (i : Nat) (l : i≤w.length) :
    record c.address incoming 0 (c.period*(w.length+i))=w.take i := by
  induction i with
  | zero =>
    apply blank
    intro j b
    rw [Nat.add_zero] at b
    apply Bool.eq_false_iff.mpr
    intro h
    have := p.delay active _ h
    omega
  | succ i ih =>
    have h : i<w.length := by omega
    have f := once c.address incoming (c.period*(w.length+i)) c.period (c.root w[i])
      (c.rootRange w[i]).2 (by
        intro j b
        have m := Nat.mul_le_mul_left c.period h
        rw [Nat.mul_succ] at m
        rw [p.initial active _ (by rw [Nat.mul_add];omega),←c.seedBit_iff,
          seedBit,Nat.add_comm (c.period*_),Nat.add_mul_div_left _ _ c.pos,
          Nat.div_eq_of_lt b,Nat.zero_add,Nat.add_sub_cancel_left,
          if_pos (by omega),dif_pos h,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt b,decide_eq_true_eq])
    rw [←Nat.add_assoc,Nat.mul_succ,merge,Nat.zero_add,ih (by omega),f,
      (c.fromRoot w[i] _).2,List.take_succ_eq_append_getElem h]

theorem Line.head (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true) :
    record c.address incoming 0 (c.period+3*(3*(c.period*w.length)))=w := by
  let n := c.period*(w.length+w.length)
  let m := c.period+3*(3*(c.period*w.length))
  have a : n=2*(c.period*w.length) := by unfold n;rw [Nat.mul_add];omega
  have z := blank c.address incoming (0+n) (m-n) (by
    intro j b
    apply Bool.eq_false_iff.mpr
    intro h
    have e := (p.initial active (0+n+j) (by unfold m at b;omega)).mp h
    have := e.bounds
    omega)
  change record _ _ _ m=_
  rw [show m=n+(m-n) by unfold m;omega,merge,z,List.append_nil,
    p.preload active _ (Nat.le_refl _),List.take_of_length_le (Nat.le_refl _)]

theorem Line.chunk (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (k : Nat) (b : 3*(c.period*w.length)≤k) :
    record c.address incoming (c.period+3*k) 3=record c.target outgoing k 1 := by
  simpa only [Nat.mul_one] using copiedChunk (c:=c) (incoming:=incoming) k 1
    (by rw [Nat.mul_one];exact fun t l => p.copy k t l b) (p.read active k)

theorem Line.fifo (p : c.Line w incoming outgoing)
    (active : ∀k,outgoing k=true → incoming (k/3)=true) (k : Nat) :
    record c.address incoming 0 (c.period+3*max (3*(c.period*w.length)) k)=
      w++record c.target outgoing 0 k := by
  induction k with
  | zero =>
    rw [Nat.max_zero,p.head active]
    exact (List.append_nil w).symm
  | succ k ih =>
    by_cases l : k<3*(c.period*w.length)
    · have b := blank c.target outgoing k 1 (by
        intro j a
        apply Bool.eq_false_iff.mpr
        intro h
        have := p.delay active _ (active _ h)
        omega)
      rw [Nat.max_eq_left (by omega)] at ih ⊢
      rw [ih,merge c.target _ 0 k 1,Nat.zero_add,b,List.append_nil]
    rw [Nat.max_eq_right (by omega)] at ih ⊢
    rw [Nat.mul_succ,←Nat.add_assoc,merge,Nat.zero_add,ih,p.chunk active _ (by omega),
      List.append_assoc,merge c.target _ 0 k 1,Nat.zero_add]

end Rule30.Penta.Toll.Swift.Nine.Code
