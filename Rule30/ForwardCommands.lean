import Rule30.ForwardScript

/-!
Read and execute every command again at every allocation. The raw
command supplied by the previous transfer serves as the selector
after the end of the finite list.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

variable (s : Pair) (p : List Bool)

def visible (s : Pair) (p : List Bool) (m r : Nat) := frame 0 (initialRow s p) m r

theorem archived {i m : Nat} (a : i≤m) (r j : Nat) (h : j<span 0 i) :
    visible s p m r j=passes (phase (load s p (i+1)) i) r j := by
  have b : span 0 i≤base 0 (i+1) := distinct 0 (Nat.lt_succ_self _)
  rw [visible,retained 0 _ a _ _ h,timed 0 _ _ _ _ (Nat.lt_of_lt_of_le h (wider 0 (by omega))),
    phase,← passes_add]
  exact Loop.prefix_equal (n:=span 0 i) (fun k u => installed s p i k (by omega)) _ _ h

theorem operates {i m : Nat} (a : i≤m) :
    let t := base 0 i
    let u := stateAt s p i
    let v := stateAt s p (i+1)
    let x := visible s p m 0
    let y := visible s p m 2
    let z := visible s p m 6
    ports x t=u ∧ x (t+14)=mode s p i ∧
    y (t+32)=v.a ∧ y (t+34)=v.b ∧
    ports z (t+70)=v ∧ z (t+84)=command v := by
  have u : base 0 i+110≤span 0 i := Nat.le_refl _
  have q := launched s p i
  have w := q.transfer.read
  dsimp only
  rw [read_ports (i:=base 0 i) (by omega) (archived s p a 0),archived s p a 0 _ (by omega),
    archived s p a 2 _ (by omega),archived s p a 2 _ (by omega),
    read_ports (i:=base 0 i+70) (by omega) (archived s p a 6),archived s p a 6 _ (by omega)]
  exact ⟨q.read.1,q.read.2,q.intermediate.2.2.1,q.intermediate.2.2.2,w⟩

theorem readback {i m : Nat} (a : i≤m) :
    let t := base 0 i+32
    let y := visible s p m 2
    let b := (stateAt s p i).b
    atTime y 1 t=(!b) ∧ atTime y 2 t=b := by
  have u : base 0 i+110≤span 0 i := Nat.le_refl _
  have q := launched s p i
  have e := q.intermediate
  dsimp only at e ⊢
  have k (r : Nat) :
      atTime (visible s p m 2) r (base 0 i+32)=
      steps (passes (phase (load s p (i+1)) i) 2) r (base 0 i+32) := by
    rw [run_eq]
    exact local_steps _ _ (fun j _ _ => archived s p a _ _ (by omega))
  rw [k,k,cancel]
  refine ⟨?_,congrArg Pair.b q.read.1⟩
  let w := passes (phase (load s p (i+1)) i) 2
  change (w (base 0 i+32) ^^ (w (base 0 i+31) || w (base 0 i+30)))=_
  unfold w
  rw [e.1,e.2.1,e.2.2.1]
  have z (v : Pair) (b : Bool) :
      ((result v b).a ^^ (false || !(result v b).b))=(!v.b) := by
    rcases v with ⟨a,c⟩
    cases a <;> cases c <;> cases b <;> rfl
  exact z _ _

theorem next_value {i m : Nat} (a : i≤m) :
    let x := visible s p m 0
    let y := visible s p m 2
    let z := visible s p m 6
    let t := base 0 i
    let u := ports x t
    let c := x (t+14)
    let j := base 0 (i+1)
    let next := visible s p (m+1) 0
    y (t+32)=decideBit u c ∧
    y (t+34)=(y (t+32) ^^ u.b) ∧
    ports z (t+70)=⟨y (t+32),y (t+34)⟩ ∧
    ports next j=ports z (t+70) ∧
    (p.length≤i+1 → next (j+14)=z (t+84) ∧
      next (j+14)=(!(y (t+32) && y (t+34)))) := by
  obtain ⟨d,e,f,g,h,l⟩ := operates s p a
  obtain ⟨u,v,_⟩ := operates s p (Nat.succ_le_succ a)
  dsimp only at d e f g h l u v ⊢
  rw [d,e,f,g,h,l,u,v]
  refine ⟨rfl,rfl,rfl,rfl,fun b => ?_⟩
  rw [natural s p _ b]
  exact ⟨rfl,rfl⟩

theorem automatic {i m : Nat} (a : i≤m) (b : p.length≤i) :
    let x := visible s p m 0
    let y := visible s p m 2
    let t := base 0 i
    let u := ports x t
    x (t+14)=(!(u.a && u.b)) ∧ y (t+32)=(u.a ^^ u.b) ∧ y (t+34)=u.a := by
  obtain ⟨d,e,f,g,_⟩ := operates s p a
  dsimp only at d e f g ⊢
  rw [d,e,f,g,stateAt,← show mode s p i=choice p i (stateAt s p i) by rfl,
    natural s p i b,computed]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Twin.Dual.Bank.Gate
