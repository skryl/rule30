import Rule30.QuickLibrary

/-!
Site 14 selects a register at site 10 or 17. The low site is
numbered 1, so the corresponding bit indices are 13, 9 and 16.
-/
namespace Rule30.Quick.Seven.Library

def slot : Bool → Bool → Bank
  | false, false => ⟨20,10,0xfd5dfdd5dfc55dfbd5df9d5df855df5d5df3d5df1d5df055df⟩
  | false, true => ⟨20,17,0xfdf5ff5f5fedf5fd5f5fcdf5fbdf5fb5f5f95f5f8df5f85f5f7df5f6df5f55f5f35f5f15f5f0df5f05f5f⟩
  | true, false => ⟨27,10,0x3f577efeeaefdfc55dfbf7abbf7e7577efc2aefdf5d5dfbe7abbf7c7577ef82aefdf⟩
  | true, true => ⟨27,17,0x7efafdff5f5fbfdbebf7f57d7efe6fafdfbdf5fbf6bebf7e57d7efc6fafdf85f5fbefbebf7db7d7efaafafdf35f5fbe2bebf7c37d7ef82fafdf⟩

def target (v : Bool) : Bank :=
  ⟨16,(Sampler.front v 0).size,(Sampler.front v 0).bits⟩

theorem target_ok {v : Bool} {x : Nat} (h : Fits x (target v)) : Mixer.Good v x := h

def pick (g : Nat) (m v : Bool) := g.testBit (2*m.toNat+v.toNat)

def pulse (c q d : Nat) : Decade.Pair := (c.testBit d,q.testBit d)

def Gate (a : Wire) (g : Nat) := ∀ m v, Sends a (slot m v) (target (pick g m v))

end Rule30.Quick.Seven.Library
