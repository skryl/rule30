import Rule30.QueueVetoRidgeWrite

/-! The unbounded compact reader on these same initial rows.
Every relevant observation is an ordinary Rule 30 cell. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def scene (a b : Bool) (w : Word) : View := fun t i =>
  Ruler.frame (install a b w).raw t ((install a b w).rank i)
def stamp (a b : Bool) (w : Word) := Needle.walk (program a b w) (scene a b w) 1

variable (a b : Bool) (w : Word)

theorem toggle (t i : Nat) : scene a b w (t+2^i) i=(!scene a b w t i) := by
  have h := (Ruler.front ((install a b w).edge i) t).1
  rw [←Ruler.add,Nat.add_comm (2^i)] at h
  exact Bool.eq_not_of_ne h

theorem clock (n : Nat) : Counts (scene a b w) n := by
  intro i _ t l
  suffices g : scene a b w t i=scene a b w 0 i from
    ⟨g,(toggle a b w t i).trans (congrArg (!·) g)⟩
  obtain ⟨m,rfl⟩ := l
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2^(i+1)=2^i+2^i by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,toggle,toggle,Bool.not_not]
    rwa [show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem original (i : Fin 4) (t : Nat) : scene a b w t i.val=Race.scene a b t i.val := by
  rw [scene,Race.scene,Board.taps,Race.taps]
  exact Ruler.same (install a b w).upper _ _ (by omega)

theorem loaded : Loaded (scene a b w) [true] := by
  intro i h
  have f : i=0 := by change i<1 at h;omega
  subst i
  exact (original a b w 0 0).trans (Race.boot a b 0)

theorem appointment (k : Nat) (l : ∀v<k,tape a b w v≠[]) :
    stamp a b w k=Needle.book (scene a b w 0) k (tape a b w k) :=
  Needle.dates (loaded a b w) (clock a b w _) l

theorem heads (k : Nat) (h : tape a b w k≠[]) :
    scene a b w (stamp a b w k).date k=(tape a b w k).head?.getD false :=
  Needle.physical (loaded a b w) (clock a b w _) h

theorem writes (k : Nat) (h : tape a b w k≠[]) :
    Needle.write (program a b w) (scene a b w) k (stamp a b w k)=
      Veil.issue (program a b w) k ((tape a b w k).head?.getD false) :=
  congrArg (Veil.issue (program a b w) k) (heads a b w k h)

theorem order (k : Nat) (h : tape a b w k≠[]) :
    let gap := Needle.due k (stamp a b w (k+1)).extent
    (stamp a b w k).date<gap ∧ gap<(stamp a b w (k+1)).date :=
  Needle.order (loaded a b w) (clock a b w _) h

theorem visits :
    stamp a b w 1=⟨3,16⟩ ∧ stamp a b w 2=⟨if a then 4 else 3,due a⟩ := by
  have e (k : Fin 3) : stamp a b w k.val=Race.stamp a b k.val := by
    have f : tape a b w k.val=Race.tape a b k.val := by
      obtain ⟨_|_|_|j,h⟩ := k <;> first | rfl | omega
    have h := Race.opening a b k
    have v : tape a b w k.val≠[] := f ▸ h.1
    rw [appointment _ _ _ _ (Veil.earlier_live _ _ _ v),Race.early,f,Needle.book,Needle.book,
      Needle.pack_eq _ _ (M:=scene a b w 0) (N:=Race.mask a b)
       (fun i _ z => (original a b w ⟨i,Nat.lt_of_lt_of_le z h.2⟩ 0).trans
         (Race.boot a b ⟨i,Nat.lt_of_lt_of_le z h.2⟩))]
  exact ⟨(e 1).trans (Race.visits a b).1,(e 2).trans (Race.visits a b).2⟩

theorem live (l : answer a b=false) (k : Nat) : tape a b w k≠[] := by
  intro g
  exact Bool.false_ne_true (l.symm.trans ((halts a b w).mp ⟨k,g⟩))

theorem sequence (l : answer a b=false) {i k : Nat} (h : i≤k) :
    (stamp a b w i).date≤(stamp a b w k).date := by
  induction k with
  | zero => rw [show i=0 by omega];omega
  | succ k ih =>
    by_cases e : i=k+1
    · rw [e];omega
    have f := ih (by omega)
    have u := order a b w k (live a b w l k)
    dsimp only at u
    omega

end Rule30.QueueVeto.Ridge
