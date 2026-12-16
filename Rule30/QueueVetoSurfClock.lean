import Rule30.QueueVetoSurfTunnel

/-! The actual reader samples the three opening ranks near
site 36 and all later ranks on the whole installed row. For the
clock proof only, extend those three local histories by the
undisturbed Swell orbits beyond their last use. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def rank (a b : Bool) (w : Word) (k : Nat) :=
  if k<3 then Swell.rank a b k else upper a b w k

def scene (a b : Bool) (w : Word) : View :=
  fun t k => Ruler.frame (row a b w) (1+t) (rank a b w k)

def stamp (a b : Bool) (w : Word) := Needle.walk (program a b w) (scene a b w) 1

def aux (a b : Bool) (w : Word) : View := fun t k =>
  if k<3 then Swell.scene a b t k else scene a b w t k

def refStamp (a b : Bool) (w : Word) := Needle.walk (program a b w) (aux a b w) 1

variable (a b : Bool) (w : Word)

theorem physical (t k : Nat) :
    scene a b w t k=run (row a b w) (1+t) (rank a b w k+↑(1+t:Nat)) := rfl

theorem large {k : Nat} (h : 3≤k) (t : Nat) :
    scene a b w t k=aux a b w t k := by
  rw [aux,if_neg (by omega)]

theorem early {t : Nat} (h : t≤64) (k : Nat) :
    scene a b w t k=aux a b w t k := by
  by_cases e : k<3
  · have r : Swell.rank a b k≤38 := by
      rw [show Swell.rank a b k=6+↑(Swell.offset k) from Swell.taps a b ⟨k,by omega⟩]
      unfold Swell.offset;split <;> omega
    rw [aux,if_pos e,physical,rank,if_pos e,Swell.position]
    exact light_cone (fun j _ l => west a b w j (by omega))
  exact large a b w (by omega) t

theorem toggle (t k : Nat) : aux a b w (t+2^k) k=(!aux a b w t k) := by
  by_cases e : k<3
  · simp only [aux,if_pos e,Swell.toggle]
  simp only [aux,if_neg e,scene,rank]
  have h := (Ruler.front (edge a b w k) (1+t)).1
  rw [←Ruler.add,Nat.add_comm (2^k),Nat.add_assoc] at h
  exact Bool.eq_not_of_ne h

theorem counts (n : Nat) : Counts (aux a b w) n := by
  intro i _ t l
  suffices g : aux a b w t i=aux a b w 0 i from
    ⟨g,(toggle a b w t i).trans (congrArg (!·) g)⟩
  obtain ⟨m,rfl⟩ := l
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2^(i+1)=2^i+2^i by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,toggle,toggle,Bool.not_not]
    rwa [show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem boot (i : Fin 4) : aux a b w 0 i.val=Swell.mask a b i.val := by
  by_cases e : i.val<3
  · rw [aux,if_pos e,Swell.boot]
  rw [show i.val=3 by omega,aux,if_neg (by decide),scene,rank,if_neg (by decide),
    aligned _ _ _ (by unfold extent;omega)]
  exact (install w).gate

theorem loaded : Loaded (aux a b w) [true] := by
  intro i h
  have f : i=0 := by change i<1 at h;omega
  subst i
  exact boot a b w 0

theorem reference (k : Nat) (l : ∀v<k,tape a b w v≠[]) :
    refStamp a b w k=Needle.book (aux a b w 0) k (tape a b w k) :=
  Needle.dates (loaded a b w) (counts a b w _) l

theorem opening (k : Fin 3) :
    tape a b w k.val=Swell.tape a b k.val := by
  obtain ⟨_|_|_|k,h⟩ := k <;> first | rfl | omega

theorem visits (k : Fin 3) : refStamp a b w k.val=Swell.stamp a b k.val := by
  have t := opening a b w k
  have s := Swell.opening a b k
  have f : tape a b w k.val≠[] := by rw [t];exact s.1
  rw [reference _ _ _ _ (Veil.earlier_live _ _ _ f),t,Swell.early _ _ k,Needle.book,Needle.book,
    Needle.pack_eq _ _ (M:=aux a b w 0) (N:=Swell.mask a b)
      (fun i _ v => boot a b w ⟨i,Nat.lt_of_lt_of_le v s.2⟩)]

end Rule30.QueueVeto.Surf
