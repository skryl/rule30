import Rule30.WatchHeadDrive
import Rule30.WatchRayBit

/-!
A short motion pulse sequence makes the Duet low register into the
first payload bit. It can be returned unchanged or complemented.
-/
namespace Rule30.Watched.Control.Motion.Head

open Vault

def expose (odd : Bool) := if odd then pulses 5 1 else pulses 6 33

theorem expose_size (odd : Bool) :
    width (expose odd)=0 ∧ time (expose odd)=6-odd.toNat := by
  cases odd <;> decide +kernel

private theorem checked (odd : Bool) (i : Duet.State) :
    Effect ⟨42,Duet.word i⟩ ⟨1,(odd ^^ Duet.first i).toNat⟩ (expose odd) := by
  have a : ∀ b : Bool,∀ j : Duet.State,cert ⟨42,Duet.word j⟩
      ⟨1,(b ^^ Duet.first j).toNat⟩ (expose b) 1=true := by decide +kernel
  intro x h;exact Vault.checked (a odd i) h

theorem exposed {x : Nat} {i : Duet.State} (h : Duet.Holds x i) (odd : Bool) :
    legal (expose odd) x=true ∧
    (result (expose odd) x).testBit 0=(odd ^^ Duet.first i) := by
  obtain ⟨a,t⟩ := checked odd i h
  have u := Match.same t 0 Nat.zero_lt_one
  refine ⟨a,u.trans ?_⟩
  exact (show ∀ b : Bool,b.toNat.testBit 0=b by decide) _

def mapper (odd : Bool) (g : Gate) : Duet.Map :=
  fun i => if odd ^^ g (!Duet.second i) then 1 else 0

theorem mapped (odd : Bool) (g : Gate) (b : Bool) :
    (odd ^^ Duet.first (mapper odd g (Ray.position b)))=g b := by
  rw [mapper,show (!Duet.second (Ray.position b))=b by cases b <;> rfl]
  cases g b <;> cases odd <;> rfl

def machine (odd : Bool) (g : Gate) :=
  Ray.loader 6 ++ (Duet.text [mapper odd g] ++ expose odd)

theorem machine_size (odd : Bool) (g : Gate) :
    width (machine odd g)=97+Duet.travel [mapper odd g] ∧
    time (machine odd g)=180+(Duet.duration [mapper odd g]+(6-odd.toNat)) := by
  rw [machine,(plus _ _).1,(plus _ _).2,(plus _ _).1,(plus _ _).2,
    Ray.loader_size.1,Ray.loader_size.2,(expose_size odd).1,(expose_size odd).2,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem machine_ok (x : Nat) (odd : Bool) (g : Gate) :
    legal (machine odd g) x=true ∧
    (result (machine odd g) x).testBit 0=g (x.testBit 0) := by
  obtain ⟨a,c⟩ := Ray.loaded x
  obtain ⟨u,d⟩ := Duet.run_ok c [mapper odd g]
  obtain ⟨l,r⟩ := exposed d odd
  obtain ⟨_,_,_,h₁,h₂⟩ := join (Ray.loader 6)
    (Duet.text [mapper odd g] ++ expose odd) (fun _ => false) x
  obtain ⟨_,_,_,e₁,e₂⟩ := join (Duet.text [mapper odd g]) (expose odd) (fun _ => false)
      (result (Ray.loader 6) x)
  rw [machine,h₁,h₂,e₁,e₂,a,u,l,r]
  exact ⟨rfl,mapped odd g _⟩

end Rule30.Watched.Control.Motion.Head
