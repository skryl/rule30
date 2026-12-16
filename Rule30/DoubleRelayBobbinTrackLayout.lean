import Rule30.DoubleRelayBobbinTrackAddress
import Rule30.DoubleRelayBobbinTrackTable

/-! Compile the requested lane and letter pairs into one program.
The only potentially shared addresses are the odd and before
requests for one letter. These may coexist on all-high padding. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

structure Layout (α : Type) where
  B : Nat
  N : Nat
  slots : List (Lane × α)
  place : α → Nat
  data : Lane → α → Word

namespace Layout

variable {α : Type}

def request (L : Layout α) (p : Lane × α) : Request :=
  ⟨p.1.stride L.B,p.1.addr L.B (L.place p.2),L.data p.1 p.2⟩

def requests (L : Layout α) := L.slots.map L.request

def program (L : Layout α) : Word := fill L.N L.requests

theorem program_length (L : Layout α) : L.program.length=L.N := fill_length _ _

structure Sound (L : Layout α) : Prop where
  base : 2≤L.B
  inside : ∀l a,(l,a)∈L.slots → L.place a<L.B/2
  injective : ∀a b,L.place a=L.place b → a=b
  divides : 16*L.B ∣ L.N
  size : ∀l a,(l,a)∈L.slots → (L.data l a).length=L.N/l.stride L.B
  overlap : ∀a,(.odd,a)∈L.slots → (.before,a)∈L.slots →
    L.data .odd a=List.replicate (L.N/Lane.odd.stride L.B) true ∧
    L.data .before a=List.replicate (L.N/Lane.before.stride L.B) true

namespace Sound

variable {L : Layout α}

theorem stride (g : L.Sound) (l : Lane) : l.stride L.B ∣ L.N := by
  apply Nat.dvd_trans _ g.divides
  cases l <;> apply Nat.mul_dvd_mul_right <;> decide

theorem accepted (g : L.Sound) : Accepted L.N L.requests := by
  constructor
  · intro u hu
    obtain ⟨⟨l,a⟩,h,rfl⟩ := List.mem_map.mp hu
    exact ⟨l.positive g.base,l.addr_lt g.base _,g.stride l,g.size l a h⟩
  intro u hu v hv i h k
  obtain ⟨⟨l,a⟩,p,rfl⟩ := List.mem_map.mp hu
  obtain ⟨⟨r,b⟩,q,rfl⟩ := List.mem_map.mp hv
  obtain ⟨e,c⟩ := address (i:=i) (l:=l) (r:=r) g.base (g.inside l a p) (g.inside r b q) h k
  obtain rfl := g.injective a b e
  rcases c with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  · exact .inr (g.overlap a p q)
  exact .inr (g.overlap a q p).symm

theorem pick (g : L.Sound) {l : Lane} {a : α} (h : (l,a)∈L.slots) :
    Track.pick (l.stride L.B) (l.addr L.B (L.place a)) L.program=L.data l a :=
  interpolate (r:=L.request (l,a)) g.accepted (List.mem_map_of_mem h)

end Sound
end Layout
end Rule30.DoubleRelay.Bobbin.Track
