import Rule30.HiddenFollowTallyBank

/-!
The low digits of the same unbounded bank are used by a gate at
contact. Seven Rule 30 ticks after the terminal pulse, one cell
says whether the signed accumulator is nonzero modulo four.
-/
namespace Rule30.HiddenFollow.Phase.Tally.Meter
open HiddenTile
open Ruler (frame)
open Grid.Revisit.PhaseCounter (Value value hi lo spin bits In)
open Grid.Revisit.PhaseCounter.Bank (reference phase)
open Grid.Revisit

theorem edge (t : Nat) : Border (reference t) 0 (18+t) := by
  refine ⟨pair (18+t),?_,?_⟩
  · intro i l
    rw [Int.zero_add,PhaseCounter.Bank.east _ _ (by omega),PhaseCounter.Bank.edgeBits,
      show (↑i:Int).toNat=i by omega]
  have e : ∀ p : Fin 34, eff (pair p.val)=pair p.val := by decide +kernel
  have z := e ⟨(18+t)%34,by omega⟩
  dsimp only [pair] at z ⊢
  rwa [Nat.mod_mod] at z

theorem last (t : Nat) : Strip (reference t) (-6) 6 (spin (value 0) t) := by
  induction t with
  | zero =>
    intro i l
    simp only [reference,if_pos (show (-6:Int)+↑i<0 by omega)]
    exact (by decide : ∀j : Fin 6,false=(spin (value 0) 0).testBit j.val) ⟨i,l⟩
  | succ t ih =>
    have g : ∀i<1, Border (frame (reference t) i) 0 (18+t+i) := by
      intro i l
      rw [show i=0 by omega,Ruler.origin]
      exact edge t
    have z := PhaseCounter.advance (j:=0) ih g
    intro i l
    have w := z i l
    rw [HiddenTile.advance,Ruler.origin] at w
    rw [PhaseCounter.Bank.next _ _ (by omega)]
    exact w

theorem digits (a : Value) (b c e : Bool) (u : List Job) :
    let t := contact (init b c e) u
    In (frame (row a b c e u) t) (ray u.length) (value (count a (init b c e) u)) := by
  intro t i l
  have z := (arrived a b c e u).2 (-6+↑i) (by omega)
  have w := last (34*count a (init b c e) u)
  rw [PhaseCounter.beats,Nat.zero_add] at w
  rw [show ray u.length-6+↑i=ray u.length+(-6+↑i) by omega]
  exact z.trans (w i l)

def residue (a : Value) (d : Bool) (u : List Job) : Value :=
  ⟨((↑a.val+total d u)%4).toNat,by omega⟩

theorem opposite (a : Value) (d : Bool) (u : List Job) :
    (value (count a d u)).val+(residue a d u).val=3 := by
  have g := (schedule a d u).1
  dsimp only [value,residue]
  omega

theorem decode : ∀r v : Value, v.val+r.val=3 →
    (true ^^ (hi v && lo v))=decide (r.val≠0) ∧
    (true ^^ hi v)=hi r ∧ lo v=(!lo r) := by decide +kernel

theorem output (a : Value) (b c e : Bool) (u : List Job) :
    let d := init b c e
    let r := residue a d u
    let y := frame (row a b c e u) (contact d u+7)
    let j := ray u.length
    y (j-6)=decide (r.val≠0) ∧ y (j-5)=hi r ∧ y (j-4)=(!lo r) := by
  obtain ⟨g,h,k⟩ := PhaseCounter.fire (x:=frame (row a b c e u) (contact (init b c e) u))
    (j:=ray u.length) (v:=value (count a (init b c e) u)) (digits a b c e u) (arrived a b c e u).1
  obtain ⟨q,v,z⟩ := decode _ _ (opposite a (init b c e) u)
  dsimp only
  rw [Ruler.add]
  exact ⟨g.trans q,h.trans v,k.trans z⟩

end Rule30.HiddenFollow.Phase.Tally.Meter
