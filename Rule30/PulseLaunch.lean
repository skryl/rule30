import Rule30.PulseFirst

/-!
The NAND and implication from the traveling front now feed the
unlimited command stream. The same material works for all inputs
and both starting gates.
-/
namespace Rule30.Rotor.Front.Pulse.Launch
open Ruler

private def pad := frame ground 9

def preload (p : Program) (d : Nat) : Bool :=
  material p 0 d ^^ frame (fun j =>
    if j< -2457 then
      if _h : address j<d then preload p (address j) else false
    else pad j) 1943 (place d)
termination_by d

def seed (p : Program) (m x y : Bool) : Row := fun j =>
  if j< -2457 then preload p (address j) else Gate.seed m x y j

private def auxiliary (p : Program) : Row := fun j =>
  if j< -2457 then preload p (address j) else pad j

private theorem loaded (p : Program) (d : Nat) :
    frame (auxiliary p) 1943 (place d)=material p 0 d := by
  let z : Row := fun j =>
    if j< -2457 then
      if _h : address j<d then preload p (address j) else false
    else pad j
  have u : ∀ k, place d<k → auxiliary p k=z k := by
    intro k hk
    unfold auxiliary z
    split
    · rw [dif_pos (by unfold address;unfold place at hk;omega)]
    rfl
  have a := unique u 1943
  have low : place d< -2457 := by unfold place;omega
  have b : z (place d)=false := by simp [z,low,address_place]
  have v : auxiliary p (place d)=preload p d := by simp [auxiliary,low,address_place]
  rw [v,b,Bool.xor_false] at a
  have w : preload p d=(material p 0 d ^^ frame z 1943 (place d)) := by rw [preload]
  rw [w] at a
  exact (show ∀ u v x : Bool, (u ^^ x)=(v ^^ x) → u=v by decide) _ _ _ a

private def witness (m x y : Bool) :=
  if y then if x then 78 else if m then 6 else 64
  else if x then 32 else 78

private def Checked (m x y : Bool) :=
  let z := evolve (Gate.data m x y) 1943
  let d := lag (Gate.result m x y)
  safe 2295 (Gate.data m x y) (evolve pairStock 9) 1943=true ∧
  LowEq (z >>> 2293) (approachWord >>> (2293-d)) (38+d) ∧
  Present entry z (2331+d) (witness m x y)

private instance (m x y : Bool) : Decidable (Checked m x y) := by unfold Checked;infer_instance

set_option maxRecDepth 25000 in
set_option maxHeartbeats 20000000 in
private theorem table (m x y : Bool) : Checked m x y := by
  cases m <;> cases x <;> cases y <;> decide +kernel

theorem right (p : Program) (m x y : Bool) (t : Nat) (j : Int) (lo : -2457≤j) :
    frame (seed p m x y) t j=frame (Gate.seed m x y) t j :=
  light_cone (fun _ _ _ => if_neg (by omega))

private theorem barrier (p : Program) (m x y : Bool) {t : Nat}
    (lt : t<1943) (j : Int) (lo : -2457≤j) (hi : j≤ -2456) :
    frame (seed p m x y) t j=frame (auxiliary p) t j := by
  have z := (earlier (table m x y).1 t lt).read (j+4750).toNat (by omega)
  rw [← evolve_add,← ground_read _ (by omega) _ (by omega),
    ← (Gate.packed_input _ _ _).after _ _,show -4750+↑(j+4750).toNat=j by omega,add] at z
  rw [right _ _ _ _ _ _ lo,z]
  apply light_cone
  intro k a _
  exact (if_neg (show ¬k< -2457 by omega)).symm

private theorem same (p : Program) (m x y : Bool) (t : Nat) (le : t≤1943) (k : Int) (lt : k< -2457) :
    frame (seed p m x y) t k=frame (auxiliary p) t k := by
  induction t generalizing k with
  | zero => rw [origin,origin,seed,auxiliary,if_pos lt,if_pos lt]
  | succ t ih =>
    have around (s : Int) (u : s≤ -2456) :
        frame (seed p m x y) t s=frame (auxiliary p) t s := by
      by_cases l : s< -2457
      · exact ih (by omega) _ l
      exact barrier _ _ _ _ (by omega) _ (by omega) u
    rw [add,add,tick,tick,around _ (by omega),around _ (by omega),around _ (by omega)]

theorem early (p : Program) (m x y v w : Bool) {t : Nat}
    (lt : t<1943) (j : Int) (lo : j≤ -2456) :
    frame (seed p m x y) t j=frame (seed p m v w) t j := by
  by_cases h : j< -2457
  · exact (same _ _ _ _ t (by omega) _ h).trans (same _ _ _ _ t (by omega) _ h).symm
  exact (barrier _ _ _ _ lt _ (by omega) lo).trans (barrier _ _ _ _ lt _ (by omega) lo).symm

theorem left (p : Program) (m x y : Bool) (j : Int) (lo : j< -2457) :
    frame (seed p m x y) 1943 j=material p 0 (address j) := by
  rw [same _ _ _ _ _ (by decide) _ lo,← loaded,place_address lo]

theorem activate (p : Program) (m x y : Bool) :
    Active p 0 (Gate.result m x y) (frame (seed p m x y) 1943) := by
  let d := lag (Gate.result m x y)
  have bound : d≤19 := lag_bound _
  obtain ⟨_,cut,g⟩ := table m x y
  refine ⟨⟨?_,?_⟩,left _ _ _ _⟩
  · intro j lo hi
    have e := cut.read (j+2457).toNat (by omega)
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,← (Gate.packed_input _ _ _).after _ _,
      show -4750+↑(2293+(j+2457).toNat:Nat)=j by omega] at e
    rw [right _ _ _ _ _ _ lo,e,packedRow]
    apply congrArg (fun z => approachWord.testBit z);omega
  obtain ⟨u,v⟩ := g
  refine ⟨_,u,fun k hk => ?_⟩
  rw [right _ _ _ _ _ _ (by omega),← v,Nat.testBit_and,Nat.testBit_shiftRight,
    show mask entry.width=Rule30.Plan.Packed.ones _ by rfl,Rule30.Plan.Packed.ones_bit,
    decide_eq_true hk,Bool.and_true,← (Gate.packed_input _ _ _).after _ _]
  congr 1;omega

theorem inputs (p : Program) (x y : Bool) :
    seed p true x y (-17)=x ∧ seed p true x y (-20)=y := by
  rw [seed,seed,if_neg (by decide),if_neg (by decide)]
  exact ⟨(Gate.direct true _ _).1,(Gate.direct true _ _).2.1⟩

theorem independent (p : Program) (x y u v : Bool) (j : Int)
    (hx : j≠ -17) (hy : j≠ -20) : seed p true x y j=seed p true u v j := by
  simp [seed,Gate.seed,hx,hy]

end Rule30.Rotor.Front.Pulse.Launch
