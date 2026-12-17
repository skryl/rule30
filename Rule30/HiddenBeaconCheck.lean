import Rule30.HiddenBeaconTable

namespace Rule30.HiddenBeacon

def Hidden (p k : Nat) := (k=25 ∧ (p=1 ∨ p=2)) ∨ (k=9 ∧ (p=14 ∨ p=15))
instance (p k : Nat) : Decidable (Hidden p k) := by unfold Hidden; infer_instance

def acceptable (p k v : Nat) :=
  let w := table v p >>> (26*k)
  Valid p k v (w%512) ((w>>>9)%512) ((w>>>18)%256)

instance (p k v : Nat) : Decidable (acceptable p k v) := by
  unfold acceptable
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

theorem checkOne : ∀ p : Fin 17, ∀ k : Fin 26,
    Hidden p.val k.val ∨ acceptable p.val k.val 1 := by
  decide +kernel

theorem checkPair : ∀ p : Fin 17, ∀ k : Fin 26, acceptable p.val k.val 5 := by
  decide +kernel

theorem receives {x : Row} {s : Int} {p k v : Nat}
    (h : Pulse x s p k v) (hp : p<17) (hk : k<26) (pos : 53≤s)
    (e : v=5 ∨ (v=1 ∧ ¬Hidden p k)) :
    ∃ u : Nat, Alarm (run x u) ∧
      68*s-1770 ≤ 10*(u:Int) ∧ 10*(u:Int) ≤ 68*s+3418 := by
  have ok : acceptable p k v := by
    rcases e with rfl | ⟨rfl,l⟩
    · exact checkPair ⟨p,hp⟩ ⟨k,hk⟩
    · exact (checkOne ⟨p,hp⟩ ⟨k,hk⟩).resolve_left l
  exact launched h hp pos ok

end Rule30.HiddenBeacon
