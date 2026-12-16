import Rule30.DoubleRelayBobbinTrackPostDovetailStore

/-! One increasing sequence of finite western tapes suffices for the entire family. Every fixed site's limit is effective. Finite histories simultaneously support all input choices. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Service
variable {α : Type} (s : Service α)

/-- No actual job argument enters this sequence. -/
def tile : Nat → Tile
  | 0 => ⟨0,fun _ => false⟩
  | n+1 => (tile n).issue s (s.visit n) n

def index (n : Nat) := (s.tile n).index s (s.visit n) n
def stamp (n : Nat) := (s.tile n).order s (s.visit n) n

theorem bounds (n : Nat) :
    n≤s.index n ∧ s.index n≤(s.stamp n).rank ∧
    (s.payload (s.visit n)).length≤(s.stamp n).rank ∧
    (s.stamp n).rank<(s.stamp n).date := by
  have g := s.high (s.index n)
  have e : (s.stamp n).rank=s.rank (s.index n) := rfl
  have q := (s.tile n).boundary s (s.visit n) n
  change _≤(s.stamp n).rank at q
  exact ⟨by unfold index Tile.index;omega,e.symm ▸ g,by omega,
    ((s.tile n).room s (s.visit n) n).2.2.2⟩

theorem stop (n : Nat) : (s.tile (n+1)).stop=(s.stamp n).stop := rfl

theorem progress (n : Nat) :
    2*(s.tile n).stop+1≤(s.tile (n+1)).stop ∧ (s.tile (n+1)).edge<(s.tile n).limit :=
  (s.tile n).length s (s.visit n) n

theorem extent (n : Nat) : n≤(s.tile n).stop := by
  induction n with
  | zero => omega
  | succ n ih => have := (s.progress n).1;omega

theorem later (n : Nat) : (s.stamp n).stop<(s.stamp (n+1)).date :=
  ((s.tile (n+1)).room s (s.visit (n+1)) (n+1)).2.2.1

theorem frozen {n m : Nat} (l : n≤m) (east : Row) :
    (s.tile m).limit≤(s.tile n).limit ∧
    ∀j≥(s.tile n).limit,(s.tile n).cord east j=(s.tile m).cord east j := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact ⟨Int.le_refl _,fun _ _=>rfl⟩
  | succ m ih =>
    by_cases e : n=m+1
    · subst n
      exact ⟨Int.le_refl _,fun _ _=>rfl⟩
    obtain ⟨k,q⟩ := ih (by omega)
    have v := (s.progress m).2
    exact ⟨by unfold Tile.limit at *;omega,fun j g =>
      (q j g).trans ((s.tile m).store s (s.visit m) m east j (by omega))⟩

/-- Pointwise limit with an arbitrary eastern continuation. -/
def sheet (east : Row) : Row := fun j => (s.tile (-j).toNat).cord east j

def west := s.sheet (fun _ => false)
def row (a : α) := s.sheet (s.east a)

theorem fixed (n : Nat) (east : Row) (j : Int) (l : (s.tile n).limit≤j) :
    (s.tile n).cord east j=s.sheet east j := by
  rcases Nat.le_total n (-j).toNat with a|a
  · exact (s.frozen a east).2 _ l
  have e := s.extent (-j).toNat
  exact ((s.frozen a east).2 j (by unfold Tile.limit Tile.edge;omega)).symm

theorem common (a : α) (j : Int) (h : j<38) : s.row a j=s.west j :=
  (s.tile (-j).toNat).west (x:=s.east a) (y:=fun _=>false) h

theorem header (a : α) (j : Int) (h : 38≤j) : s.row a j=s.east a j :=
  (s.tile (-j).toNat).header _ j h

theorem histories (n : Nat) (a : α) (t : Nat) (l : t≤(s.tile n).stop)
    (j : Int) (m : -884≤j) :
    run ((s.tile n).cord (s.east a)) t j=run (s.row a) t j :=
  light_cone (fun i q _ => s.fixed n _ i (by unfold Tile.limit Tile.edge;omega))

end Service

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
