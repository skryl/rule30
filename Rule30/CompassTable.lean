import Rule30.CompassSilence
import Rule30.CompassPrefixes

/-!
Two unedited writes feed a later sample on the same trajectory.
The initial right word selects any two-input Boolean operation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write

def pair (a b : Bool) : Program
  | 0 => set a
  | 1 => set b
  | _ => sample

def seedOf (k : Fin 16) : Nat :=
  [38,15,28,31,68,39,3,17,78,4,19,8,30,0,9,7][k.val]?.getD 0

def apply2 (k : Fin 16) (a b : Bool) := k.val.testBit (2*a.toNat+b.toNat)

set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

private def store (b : Bool) (s : Nat) :=
  let y := Prefix.steps (prepend s) 953
  let v := if y.testBit 1977=b then y else y ^^^ (1 <<< 1977)
  Prefix.steps (v ^^^ (1 <<< 1978)) 1681

private def pick (a b : Bool) (s : Nat) :=
  (Prefix.steps (prepend (store b (store a s))) 953).testBit 1977

private theorem store_eq (b : Bool) (s : Nat) : store b s=(set b).next s := by
  unfold store
  simp only [Prefix.steps_eq]
  rfl

private theorem pick_eq (a b : Bool) (s : Nat) : pick a b s=answer (pair a b) s 2 := by
  rw [pick,store_eq,store_eq,Prefix.steps_eq]
  change bitAt ((set b).next ((set a).next s))=sample.result (bitAt ((set b).next ((set a).next s)))
  simp [sample,Command.result]

private theorem values : ∀ k : Fin 16, ∀ a b : Bool,
    pick a b (startWord (seedOf k))=apply2 k a b := by
  decide +kernel

theorem table (k : Fin 16) (a b : Bool) :
    answer (pair a b) (startWord (seedOf k)) 2=apply2 k a b :=
  (pick_eq _ _ _).symm.trans (values k a b)

theorem pair_read (a b : Bool) (k : Fin 16) :
    let x := compile (pair a b) 3 (seedOf k)
    run x 953 296=a ∧ run x 3587 296=b ∧ run x 6221 296=apply2 k a b ∧
    run x 7059 150=(!apply2 k a b) := by
  have h := (active (pair a b) (seedOf k) (by decide : 2<3)).observe
  dsimp only at h
  rw [table] at h
  exact ⟨(active _ _ (by decide : 0<3)).observe.2.2.2.2.2.1,
    (active _ _ (by decide : 1<3)).observe.2.2.2.2.2.1,h.2.2.2.2.2⟩

theorem pair_short (a b : Bool) (k : Fin 16) :
    let x := short (pair a b) 3 (seedOf k)
    run x 953 296=a ∧ run x 3587 296=b ∧ run x 6221 296=apply2 k a b ∧
    run x 7059 150=(!apply2 k a b) := by
  have h := (short_active (pair a b) (seedOf k) (by decide : 2<3)).observe
  dsimp only at h
  rw [table] at h
  exact ⟨(short_active _ _ (by decide : 0<3)).observe.2.2.2.2.2.1,
    (short_active _ _ (by decide : 1<3)).observe.2.2.2.2.2.1,h.2.2.2.2.2⟩

def code (f : Bool → Bool → Bool) : Fin 16 :=
  ⟨(f false false).toNat + 2*(f false true).toNat +
    4*(f true false).toNat + 8*(f true true).toNat, by
    cases f false false <;> cases f false true <;>
      cases f true false <;> cases f true true <;> decide⟩

theorem code_eq (f : Bool → Bool → Bool) (a b : Bool) :
    apply2 (code f) a b=f a b := by
  cases a <;> cases b <;> simp only [apply2,code] <;>
    cases f false false <;> cases f false true <;>
    cases f true false <;> cases f true true <;> decide

theorem realize (f : Bool → Bool → Bool) :
    ∃ w≤78, ∀ a b : Bool,
      let x := short (pair a b) 3 w
      run x 953 296=a ∧ run x 3587 296=b ∧ run x 6221 296=f a b ∧
      run x 7059 150=(!f a b) := by
  have h : ∀ k : Fin 16, seedOf k≤78 := by decide +kernel
  refine ⟨seedOf (code f),h _,fun a b => ?_⟩
  simpa only [code_eq] using pair_short a b (code f)

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
