import Rule30.QueueVetoRaceRanks

/-! The compact reader uses the physical time directly. Commands
after the two generated heads are covered at every live step. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def scene (a b : Bool) : View := fun t i => Ruler.frame (row a b) t (rank a b i)
def stamp (a b : Bool) := Needle.walk (program a b) (scene a b) 1
def due (a : Bool) : Nat := if a then 64 else 32

variable (a b : Bool)

theorem toggle (t i : Nat) :
    scene a b (t+2^i) i=(!scene a b t i) := by
  have h := (Ruler.front (edge a b i) t).1
  rw [←Ruler.add,Nat.add_comm (2^i)] at h
  exact Bool.eq_not_of_ne h

theorem clock (n : Nat) : Counts (scene a b) n := by
  intro i _ t l
  suffices g : scene a b t i=scene a b 0 i from
    ⟨g,(toggle a b t i).trans (congrArg (!·) g)⟩
  obtain ⟨m,rfl⟩ := l
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2^(i+1)=2^i+2^i by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,toggle,toggle,Bool.not_not]
    rwa [show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem boot (i : Fin 4) : scene a b 0 i.val=mask a b i.val := by
  rw [scene,Ruler.origin,taps,start]
  exact (by decide +kernel : ∀a b,∀i : Fin 4,
    (data a b).testBit (offset i.val)=mask a b i.val) a b i

theorem loaded : Loaded (scene a b) [true] := by
  intro i h
  have f : i=0 := by change i<1 at h;omega
  subst i
  exact boot a b 0

theorem appointment (k : Nat) (l : ∀v<k,tape a b v≠[]) :
    stamp a b k=Needle.book (scene a b 0) k (tape a b k) :=
  Needle.dates (loaded a b) (clock a b _) l

theorem heads (k : Nat) (h : tape a b k≠[]) :
    run (row a b) (stamp a b k).date (rank a b k+↑(stamp a b k).date)=
      (tape a b k).head?.getD false :=
  Needle.physical (loaded a b) (clock a b _) h

theorem writes (k : Nat) (h : tape a b k≠[]) :
    Needle.write (program a b) (scene a b) k (stamp a b k)=
      Veil.issue (program a b) k ((tape a b k).head?.getD false) := by
  exact congrArg (Veil.issue (program a b) k) (heads a b k h)

theorem order (k : Nat) (h : tape a b k≠[]) :
    let gap := Needle.due k (stamp a b (k+1)).extent
    (stamp a b k).date<gap ∧ gap<(stamp a b (k+1)).date :=
  Needle.order (loaded a b) (clock a b _) h

theorem opening (k : Fin 3) : tape a b k.val≠[] ∧ k.val+(tape a b k.val).length≤4 :=
  (by decide +kernel : ∀a b,∀i : Fin 3,tape a b i.val≠[] ∧ i.val+(tape a b i.val).length≤4) a b k

theorem early (k : Fin 3) :
    stamp a b k.val=Needle.book (mask a b) k.val (tape a b k.val) := by
  rw [appointment _ _ _ (Veil.earlier_live _ _ _ (opening a b k).1),Needle.book,Needle.book,
    Needle.pack_eq _ _ (M:=scene a b 0) (N:=mask a b)
      (fun i _ v => boot a b ⟨i,Nat.lt_of_lt_of_le v (opening a b k).2⟩)]

theorem visits :
    stamp a b 1=⟨3,16⟩ ∧ stamp a b 2=⟨if a then 4 else 3,due a⟩ := by
  refine ⟨(early a b 1).trans ?_,(early a b 2).trans ?_⟩ <;>
    cases a <;> cases b <;> decide +kernel

theorem readA : run (row a b) 16 51=a := by
  have z := heads a b 1 (opening a b 1).1
  rw [(visits a b).1,show rank a b 1=35 from taps a b 1,(generation a b a b).2.2.1] at z
  exact z

theorem readB : run (row a b) (due a) (34+↑(due a))=b := by
  have z := heads a b 2 (opening a b 2).1
  rw [(visits a b).2,show rank a b 2=34 from taps a b 2,(generation a b a b).2.2.2] at z
  exact z

end Rule30.QueueVeto.Race
