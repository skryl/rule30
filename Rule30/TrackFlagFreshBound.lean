import Rule30.TrackFlagFreshTiming

/-! Startup costs ten extra states at the packet layer. The
entire packed receiver still fits in 74 bits for the first
compiler and 63 for the twin, excluding the read-only table. -/
namespace Rule30.TrackPairRead.Fresh
open TrackFlag.Slate
open TrackFlag.Slate.Registers (pair)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {p : CTS.Program} {A : Type} {n : Nat}

def gateCode (f : A → Fin n) : Gate A → Fin (10+n)
  | .wait i => ⟨i.val,by omega⟩
  | .active s => ⟨10+(f s).val,by omega⟩

theorem gateUnique {f : A → Fin n} (h : ∀{x y},f x=f y → x=y)
    {s t : Gate A} (d : gateCode f s=gateCode f t) : s=t := by
  have a := congrArg Fin.val d
  cases s <;> cases t <;> simp only [gateCode] at a
  all_goals first | omega | skip
  case wait.wait => exact congrArg Gate.wait (Fin.ext a)
  case active.active => exact congrArg Gate.active (h (Fin.ext (Nat.add_left_cancel a)))

def encode (f : A → Fin n) (s : Reader A) : Fin (46*(10+n)) :=
  pair (Pocket.code s.delay) (gateCode f s.gate)

theorem encoded {f : A → Fin n} (h : ∀{x y},f x=f y → x=y)
    {s t : Reader A} (d : encode f s=encode f t) : s=t := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨x,y⟩
  simp only [encode] at d
  obtain ⟨l,k⟩ := Registers.split d
  rw [Pocket.unique l,gateUnique h k]

def code (x : Pocket.Packet p) : Fin (4099*Pocket.pointers p) :=
  pair (Pocket.piece x.data) (Pocket.number x.pointer)

theorem unique {s t : Pocket.Packet p} (d : code s=code t) : s=t := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨x,y⟩
  simp only [code] at d
  obtain ⟨l,k⟩ := Registers.split d
  rw [Pocket.indexed l,Pocket.distinguish k]

theorem pocketUnique {s t : Reader (Pocket.Packet p)} (d : encode code s=encode code t) :
    s=t := encoded unique d

theorem soloUnique {s t : Reader (Registers.Buffer p)}
    (d : encode Registers.key s=encode Registers.key t) : s=t :=
  encoded Registers.unique d

def count (p : CTS.Program) := 46*(10+4099*Pocket.pointers p)

theorem size {n : Nat} (e : p.size=8) (h : (Pocket.lengths p).sum≤n) :
    count p≤46*(10+4099*(9+n)) := by
  unfold count Pocket.pointers
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) h)) _)

theorem bound : count Fixed.source≤2^74 ∧ count Twin.Fixed.program≤2^63 :=
  ⟨Nat.le_trans (size Fixed.eight Fixed.size_bound) (by decide),
   Nat.le_trans (size (p:=Twin.Fixed.program) rfl Twin.Fixed.size_bound) (by decide)⟩

theorem soloBound :
    46*(10+Registers.count Fixed.source)≤2^89 ∧ 46*(10+Registers.count Twin.Fixed.program)≤2^78 :=
  ⟨Nat.le_trans (Nat.mul_le_mul_left 46 (Nat.add_le_add_left Registers.eight 10)) (by decide),
   Nat.le_trans (Nat.mul_le_mul_left 46 (Nat.add_le_add_left Registers.twin 10)) (by decide)⟩

end Rule30.TrackPairRead.Fresh
