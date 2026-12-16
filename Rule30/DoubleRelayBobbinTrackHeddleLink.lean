import Rule30.DoubleRelayBobbinTrackHeddleEdit
import Rule30.Packet

/-! Two successive registered gates on independently editable input
cells. The second gate accepts the actual first value, or any value
substituted at that one cell on tick 11. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Link
open Packet
open Plan.Packed (join)
set_option Elab.async false

structure Code where
  base : Nat
  first : Nat
  second : Nat
  third : Nat
  op : Bool → Bool → Bool
  invert : Bool

def code (m : Fin 7) : Code := match m.val with
  | 0 => ⟨0x20c,6,7,10,fun a b => !(a || b),true⟩
  | 1 => ⟨0x121,4,5,6,fun a b => a || b,true⟩
  | 2 => ⟨0x645,5,7,10,fun a b => a || b,false⟩
  | 3 => ⟨0x472,2,4,11,fun a b => a == b,true⟩
  | 4 => ⟨0x1cb2,2,4,10,fun a b => a == b,false⟩
  | 5 => ⟨0x224,2,5,8,fun a b => a || !b,true⟩
  | _ => ⟨0x424,2,5,11,fun a b => a || !b,false⟩

def value (m : Fin 7) (u c : Bool) := u || (c ^^ (code m).invert)

def patch (m : Fin 7) (a b c : Bool) :=
  let k := code m
  k.base + (a.toNat <<< (k.first-2)) + (b.toNat <<< (k.second-2)) +
    (c.toNat <<< (k.third-2))

def board (east : Row) (m : Fin 7) (a b c : Bool) : Row :=
  install fun i => if i<25 then (patch m a b c).testBit (i-2).toNat else east i

def next (z : Nat) := evolve (join 1 11 0x468 z) 11
def put (z : Nat) (b : Bool) := (z/2)*2+b.toNat

variable {x : Row} {n z : Nat}

/-- Only the eleven western cells and the actual eastern digits
in the indicated light cone enter this calculation. -/
theorem advance (h : Ready x) (p : Has x 2 (n+11) z) :
    Has (run x 11) 2 n (next z) := by
  have west : Has x (-9) 11 0x468 := by
    intro i l
    rw [h.west _ (by omega)]
    have f : ∀j : Fin 11,(0x468 : Nat).testBit j.val=
        install (fun _ => false) (-9+↑j.val) := by decide +kernel
    rw [f ⟨i,l⟩]
    simp [install,show (-9+↑i:Int)<2 by omega]
  have u : Has x (-9+↑(11:Nat)) (n+11) z := p
  exact (west.append u).after 11 (by omega)

theorem changed (p : Has x 2 n z) (b : Bool) :
    Has (set x b) 2 n (put z b) := by
  intro i l
  cases i with
  | zero =>
    rw [put,Nat.testBit_zero,set,Int.natCast_zero,Int.add_zero,if_pos rfl]
    cases b <;> simp <;> omega
  | succ i =>
    rw [put,Nat.testBit_succ,show (z/2*2+b.toNat)/2=z/2 by cases b <;> simp <;> omega,
      ←Nat.testBit_succ,p _ l,set,if_neg (by omega)]

private theorem first : ∀m : Fin 7,∀a b c : Bool,
    (next (patch m a b c)).testBit 0=(code m).op a b := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem second : ∀m : Fin 7,∀a b c u : Bool,
    (next (put (next (patch m a b c)) u)).testBit 0=value m u c := by
  decide +kernel

/-- Intervention on just one actual register cell. -/
theorem controlled (m : Fin 7) (a b c u : Bool) (h : Ready x)
    (p : Has x 2 23 (patch m a b c)) :
    run (set (run x 11) u) 11 2=value m u c := by
  have g : Ready (run x 11) := h.returning 1
  have q := changed (advance h (n:=12) p) u
  have f := advance (g.set u) (n:=1) q 0 (by decide)
  rw [second] at f
  exact f.symm

theorem linked (m : Fin 7) (a b c : Bool) (h : Ready x)
    (p : Has x 2 23 (patch m a b c)) :
    run x 11 2=(code m).op a b ∧
    run x 22 2=value m (run x 11 2) c := by
  have e := advance h (n:=12) p 0 (by decide)
  rw [first] at e
  refine ⟨e.symm,?_⟩
  have f := controlled m a b c (run x 11 2) h p
  have u : set (run x 11) (run x 11 2)=run x 11 := by
    funext i
    rw [set]
    split
    · next v => rw [v]
    rfl
  rw [u,←run_add] at f
  exact f

theorem loaded (east : Row) (m : Fin 7) (a b c : Bool) :
    Ready (board east m a b c) ∧ Has (board east m a b c) 2 23 (patch m a b c) := by
  refine ⟨armed _,?_⟩
  intro i l
  rw [board,install,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (2+↑i-2:Int).toNat=i by omega]

/-- Each input is a single independent initial site. The entire
remaining row agrees with the same all-low control. -/
theorem literal (east : Row) (m : Fin 7) (a b c : Bool) (i : Int) :
    let k := code m
    board east m a b c i=
      if i=k.first then a else if i=k.second then b else if i=k.third then c
      else board east m false false false i := by
  have f : ∀n : Fin 7,2≤(code n).first ∧ (code n).first<(code n).second ∧
      (code n).second<(code n).third ∧ (code n).third<25 := by decide +kernel
  have g := f m
  dsimp only
  by_cases l : 2≤i ∧ i<25
  · have t : ∀n : Fin 7,∀u v w : Bool,∀j : Fin 23,
        (patch n u v w).testBit j.val=
          if j.val+2=(code n).first then u else
          if j.val+2=(code n).second then v else
          if j.val+2=(code n).third then w else (patch n false false false).testBit j.val :=
      by decide +kernel
    have e := t m a b c ⟨(i-2).toNat,by omega⟩
    dsimp only at e
    simp only [board,install,if_neg (by omega : ¬i< -3),if_neg (by omega : ¬i<2),
      if_pos l.2,show (i-2).toNat+2=(code m).first ↔ i=(code m).first by omega,
      show (i-2).toNat+2=(code m).second ↔ i=(code m).second by omega,
      show (i-2).toNat+2=(code m).third ↔ i=(code m).third by omega] at e ⊢
    exact e
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases v : i<2
  · simp [board,install,v]
  simp [board,install,v,show ¬i<25 by omega]

/-- Overwriting the intermediate NOR changes the following answer
exactly when c is high. Both stages run on the same stock. -/
theorem nor (east : Row) (a b c : Bool) :
    let y := board east 0 a b c
    run y 11 2= !(a || b) ∧ run y 22 2= !((a || b) && c) ∧
      ∀u : Bool,run (set (run y 11) u) 11 2=(u || !c) := by
  obtain ⟨h,p⟩ := loaded east 0 a b c
  obtain ⟨l,r⟩ := linked _ _ _ _ h p
  refine ⟨l,?_,?_⟩
  · rw [r,l]
    cases a <;> cases b <;> cases c <;> rfl
  intro u
  have g := controlled _ _ _ _ u h p
  rw [g]
  cases c <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Link
