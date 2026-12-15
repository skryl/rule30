import Rule30.HiddenTilePaceCold

/-!
Three paths through a moving period-34 signal. A Weigh block reacts
to phase by taking 34 more ticks on zero than on one. Turn exchanges
the two phases. The erase block normalizes it. All blocks expose the same idle pair on their lower
rays until the leading edge arrives.
-/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

inductive Block where
  | weigh | turn | erase
  deriving DecidableEq

open Block

def span : Block → Nat
  | weigh => 1401
  | turn => 1242
  | erase => 1293

def skew : Block → Nat
  | weigh => 27
  | turn => 32
  | erase => 22

def shift (b : Block) (s : Bool) := match b with
  | weigh => s
  | turn => !s
  | erase => false

def delay (b : Block) (s : Bool) := match b with
  | weigh => if s then 1061 else 1095
  | turn => if s then 928 else 980
  | erase => if s then 972 else 998

def phase (s : Bool) := if s then 28 else 2

def tip (s : Bool) : Nat := if s then 0x18f15fd58 else 0x722eabc6

def pulse (x : Row) (j : Int) (s : Bool) := Strip x j 34 (tip s)

def wait (s : Bool) := if s then 725 else 699

def leader : Nat := 0xc94471a5c3e9c87e8fca788baf96f9ce920f4740f0177a45358d048f245f7e86017403ef1225eb9843eeb335ca4bd9800630f377d8b6c2a74317d446245762e3831b8bdc19c3781a5499e2dc4700f43c751685726e7f1e8fbb8048e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912

def pad : Nat := 240*2^948+leader

def marker (s : Bool) := s.toNat*2^957+pad

def pair (t : Nat) := (0x98333983958d9b333 >>> (2*(t%34)))%4

def initial : Block → Nat
  | weigh => 0x1c41a2f46dd00dc453f912a0ec32713f2bbdf23e160ca2ac45cee36e85da93e62d1f78575126787fad97e2b7eca64a675abb095b7b8487cf91840635aa3371809d243244bbe3d2b8a6ff107ac96ed5f302d9ec9d4ca435fe88b85fac7c95b750eddf15b268d3a71d800c8e68f93b560a7054123c917dfa1805d3d223466ceceaf49e9494e00869fa343cd242f32d4339dbc14bf77a09d94adface71ba02184b2dd91cddbb3042b7bdb70cb03e300ea4
  | turn => 0x388345e8dba01b88a7f22541d864e27e577be47c2c1945588b9dc6dd0bb527cc5a3ef0aea24cf0ff5b2fc56fd94c94ceb57612b6f7090f9f23080c6b5466e3013a48648977c7a5714dfe20f592ddabe605b3d93a99486bfd1170bf58f92b6ea1dbbe21abf20544bfb3faede91fba23b7c096a7bd9b5d9ec818213551d8e8b8e02fb79b693612e7140ff2b9029cf12d0c9f1b44de7614f00736de1dd
  | erase => 0x1c41a2f46dd00dc453f912a0ec32713f2bbdf23e160ca2ac45cee36e85da93e62d1f78575126787fad97e2b7eca64a67a4af021c7c7810f6e08b414daf1c3e0458c79cbd667a00eba3c58587681f839bdfa6c309df80b3e1f5ad58f659d7642a4d6125e5d63eb1f8be43b6a406c2dd102838d3dcbbfab5d7e8401dd4ec2b88750de5034e1223a9eb125df2a1d115485fa2ca1cd61b78c91ee9f49a096d4535e6225d

def wall (b : Block) : Nat → Nat
  | 0 => initial b
  | t+1 => tick (2^(span b)*pair t+wall b t)%2^(span b)

def field (b : Block) (t : Nat) := wall b (t%34)

theorem align (b : Block) (s : Bool) :
    (phase s+skew b+delay b s)%34=phase (shift b s)%34 := by
  cases b <;> cases s <;> decide

theorem period (b : Block) : ∀ t : Fin 34,
    field b t.val<2^(span b) ∧ field b t.val%4=pair (t.val+skew b) ∧
    tick (2^(span b)*pair t.val+field b t.val)%2^(span b)=field b (t.val+1) := by
  cases b <;> decide +kernel

theorem field_step (b : Block) (t : Nat) :
    field b t<2^(span b) ∧ field b t%4=pair (t+skew b) ∧
    tick (2^(span b)*pair t+field b t)%2^(span b)=field b (t+1) := by
  have h := period b ⟨t%34,by omega⟩
  dsimp only [field,pair] at h ⊢
  rw [Nat.mod_mod,show (t%34+skew b)%34=(t+skew b)%34 by omega,
    show (t%34+1)%34=(t+1)%34 by omega] at h
  exact h

end Rule30.ForwardLoom.Weave
