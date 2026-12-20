import Rule30.TrackSpoolSpindleReelRankConfig

/-!
Two complete source commands. A fixed frame template specifies the
positions of the obligatory zeros, preserving variable positions
of all the one-hot marks. All sampling locations depend on geometry.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Pass (depth)
set_option maxHeartbeats 4400000
set_option maxRecDepth 3600

def cost (n : Nat) := 2*n+2
def limit (n t : Nat) := cost n+cost t
def budget (P : Word) (t : Nat) := (P.length+2)*t+(P.length+2)*(P.length+2)
def seed (P : Word) (ns : List Nat) (n t : Nat) (w : Word) := board P n (plan P ns n t) w

def observe (P : Word) (x : Row) (n t c i : Nat)
    (m : Nat := budget P t) : Switch.Config P :=
  if i≤cost n then prior P x n m c i else
  let r := i-(cost n+1)
  if r%2=0 then write P x n m c (r/2) t else returned P x n m c (r/2) t

theorem consecutive {p : CTS.Program} (c : CTS.Config p) (i j : Nat) :
    Code.epoch c (i+j)=Code.epoch (Code.epoch c i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,Code.epoch,ih];rfl

variable {P w : Word} {x : Row} {n t i k : Nat} {ns : List Nat}

theorem Width.exit (h : Width w n) (P : Word) :
    Code.epoch (Switch.source P w) (cost n)=Switch.source P (generated P n w) := by
  have g := Switch.epoch P w (n+1) false
  rw [(h.turn P).2,Nat.mul_succ] at g
  exact g

theorem Width.value (P : Word) (l : w.length%2^(k+2)=2^k) :
    generated P (k+1) w=Track.Select P w k := by
  have h : Width w (k+1) := ⟨k,l,rfl⟩
  have q := (h.turn P).2
  rw [Switch.round,Track.selected _ _ k l] at q
  exact (Prod.mk.inj q).2.symm

variable {m : Nat}

theorem both (h : Bank x P n (plan P ns n t) w m) (e : Valid P w ns n t) (l : k≤t) :
    let c := Switch.source P (generated P n w)
    write P x n m w.length k t=Code.epoch c (2*k+1) ∧
    returned P x n m w.length k t=Code.epoch c (2*k+2) := by
  by_cases a : k=t
  · subst k;exact late h e
  exact early h e (by omega)

theorem through (h : Bank x P n (plan P ns n t) w m) (e : Valid P w ns n t) (l : i≤limit n t) :
    let c := Switch.source P w
    observe P x n t w.length i m=iterateSource CTS.next c (Code.elapsed c i) := by
  dsimp only
  rw [observe]
  split
  · rename_i r
    have a := e.first.depth_eq
    rw [←a] at h r ⊢
    exact h.through e.first.positive r
  rename_i r
  let d := i-(cost n+1)
  have p : d/2≤t := by unfold d;unfold limit cost at *;omega
  have a := both h e p
  rw [Code.source,show Code.epoch (Switch.source P w) i=
    Code.epoch (Switch.source P w) (cost n+(i-cost n)) by rw [Nat.add_sub_of_le (by omega)],
    consecutive,e.first.exit]
  dsimp only
  split
  · rw [show i-cost n=2*(d/2)+1 by unfold d;omega]
    exact a.1
  rw [show i-cost n=2*(d/2)+2 by unfold d;omega]
  exact a.2

theorem physical (e : Valid P w ns n t) :
    let x := seed P ns n t w
    let c := Switch.source P w
    (∀i,i≤limit n t → observe P x n t w.length i=
      iterateSource CTS.next c (Code.elapsed c i)) ∧
    observe P x n t w.length (cost n)=Switch.source P (generated P n w) ∧
    observe P x n t w.length (limit n t)=Switch.source P (generated P t (generated P n w)) := by
  have h := installed P w n (plan P ns n t)
  refine ⟨fun _ g => through h e g,?_,?_⟩
  · exact (through h e (Nat.le_add_right _ _)).trans ((Code.source _ _).trans (e.first.exit P))
  refine (through h e (Nat.le_refl _)).trans ?_
  rw [Code.source,limit,consecutive,e.first.exit,e.second.exit]

end Rule30.TrackSpool.Spindle.Reel.Rank
