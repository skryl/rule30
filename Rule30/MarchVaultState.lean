import Rule30.MarchVault
import Rule30.MovingReelMarchDriveExterior

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

/-! A pair of literal input pins and the return invariant.
All other cells of the initial row are independent of their values. -/

def data (x y : Bool) : Row := fun i =>
  if i=3 then x else if i=4 then y else (0x3a3:Nat).testBit i.toNat

def install (p : Program) (x y : Bool) : Row := boot p (data x y)

def At (z : Row) (p : Program) (k v : Nat) :=
  Drive.West (station z k) (Drive.skip p k) ∧ word (station z k) 0 13=v

variable {p : Program} {x y : Bool} {z : Row} {w v k : Nat} {c : Command}

theorem inputs (p : Program) (x y : Bool) :
    install p x y 3=x ∧ install p x y 4=y := by
  simp [install,Drive.boot,data]

theorem shared (p : Program) (x y u b : Bool) {i : Int} (l : i≠3) (r : i≠4) :
    install p x y i=install p u b i := by
  simp [install,Drive.boot,data,l,r]

theorem blank (p : Program) (x y : Bool) {i : Int} (l : 10≤i) :
    install p x y i=false := by
  rw [install,Drive.boot,if_neg (by omega),data,if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x3a3<2^10 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem start (p : Program) (x y : Bool) : At (install p x y) p 0 (pins x y) := by
  have e : station (install p x y) 0=install p x y := by
    funext i
    simp [station,position,run,view]
  rw [At,e,show Drive.skip p 0=p by funext i;simp [Drive.skip]]
  refine ⟨Drive.loaded _ _,?_⟩
  rw [install,Drive.startData]
  cases x <;> cases y <;> decide +kernel

theorem At.go (h : At z p k w) (e : p k=some c) (g : Good c w v) :
    At z p (k+1) v := by
  have b : Drive.skip p k 0=some c := by simpa [Drive.skip] using e
  have t := Drive.runOnce b h.1 h.2 g
  rw [Drive.chain] at t
  rw [At,nextStation]
  exact t

theorem At.read (h : At z p k (stored x)) :
    run z (26*k) (position k+8)=x := by
  have e := Center.word_bit (station z k) 0 (show 8<13 by decide)
  rw [h.2,measured] at e
  simpa [station,view] using e.symm

theorem At.park (h : At z p k (record x y)) (n : Nat)
    (e : ∀i<n,p (k+i)=some retain) : At z p (k+n) (record x y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (ih (fun i l => e i (by omega))).go (e n (by omega)) (hold x y)

theorem loaded (p : Program) (e : p 0=some loader) (x y : Bool) :
    At (install p x y) p 1 (record x y) :=
  (start p x y).go e (load x y)

theorem packed (h : At z p k (record x y)) :
    word (run z (26*k)) (position k) 13=record x y := by
  rw [← h.2]
  exact Center.words_equal (fun i _ => by simp [station,view])

/-! A fixed pair of backgrounds and one unbounded run per
input. Neither the installer nor the western half contains a bound. -/

def rail : Program
  | 0 => some loader
  | _+1 => some retain

theorem convey (x y : Bool) (n : Nat) :
    At (install rail x y) rail (n+1) (record x y) := by
  rw [Nat.add_comm]
  apply (loaded rail rfl x y).park
  intro i _
  rw [Nat.add_comm]
  rfl

theorem infinite (x y : Bool) (n : Nat) :
    word (run (install rail x y) (26*(n+1))) (position (n+1)) 13=record x y :=
  packed (convey x y n)

theorem exterior :
    ∃s r : Nat,0<r ∧ s+r≤2^104 ∧
      ∀x y j,j≤(-79:Int)-s → install rail x y (j-r)=install rail x y j := by
  have q : Drive.Period rail 1 1 := by
    refine ⟨by decide,?_⟩
    funext i
    simp [Drive.skip,Nat.add_comm _ i,rail]
  obtain ⟨s,r,l,b,g⟩ := Drive.common (x:=data false false) q
    (convey false false 0).1 (convey false false 1).1
  refine ⟨s,r,l,b,fun x y j h => g (data x y) j (by omega)⟩

end Rule30.MovingReel.March.Vault
