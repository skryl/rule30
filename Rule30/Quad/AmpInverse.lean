import Rule30.Quad.AmpStock

/-!
The preimage scan synchronizes within a single period for each
phase of this wall. A requested supply at the end of the program
therefore requires a finite patch initially, with one fixed absolute
background for programs of all lengths.
-/
namespace Rule30.Quad.Amp
open Ruler Packet Glider
open Glider.Courier (Below tick cancel)

private def recover (a : Nat) : Nat → Bool → Bool → Bool × Bool
  | 0,b,c => (b,c)
  | n+1,b,c => recover a n (localRule (a.testBit n) b c) b

variable {x : Row} {i j : Int} {n t a : Nat}

private theorem backPair (h : Has (frame x 1) i n a) :
    (x i,x (i+1))=recover a n (x (i+n)) (x (i+n+1)) := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    have z := h n (by omega)
    rw [tick] at z
    rw [recover,z,show i+↑(n+1:Nat)=i+↑n+1 by omega,
      show i+↑n+1+1=i+↑n+2 by omega,cancel]
    exact ih (fun k hk => h k (by omega))

private theorem sync (r : Fin 8) (b c : Bool) :
    recover (phase (r.val+1)) 46 b c=((phase r.val).testBit 0,(phase r.val).testBit 1) := by
  decide +revert +kernel

private theorem previous (h : Below (frame x 1) (frame (wall j) (t+1)) i)
    (a : (i-j)%46=0) (r : t<8) :
    Below x (frame (wall j) t) (i-46) := by
  have z : (i-46-j)%46=0 := by omega
  have b : Has (frame x 1) (i-46) 46 (phase (t+1)) :=
    fun k hk => (readPhase z (by omega) k hk).trans (h _ (by omega)).symm
  have eq := (backPair b).trans (sync ⟨t,r⟩ _ _)
  have e := readPhase z (Nat.le_of_lt r)
  rw [e _ (by decide),e _ (by decide),Int.natCast_zero,Int.add_zero] at eq
  rw [add] at h
  exact (h.mono (by omega)).back (congrArg Prod.fst eq) (congrArg Prod.snd eq)

private theorem reverse (h : Below (frame x t) (frame (wall j) t) i)
    (a : (i-j)%46=0) (r : t≤8) :
    Below x (wall j) (i-46*↑t) := by
  induction t generalizing i with
  | zero =>
    rw [origin,origin] at h
    simpa using h
  | succ t ih =>
    rw [add x] at h
    rw [show i-46*↑(t+1:Nat)=i-46-46*↑t by omega]
    exact ih (previous h a (by omega)) (by omega) (by omega)

/-- Enough of the previous wall is recovered for the next application. -/
theorem wall_back (h : Below (frame x 8) (wall (j-14)) (j-14-506-414*↑n)) :
    Below x (wall j) (j-506-414*↑(n+1:Nat)) := by
  rw [←wall_pass] at h
  have b := reverse (h.mono (k:=j-552-414*↑n) (by omega)) (by omega) (Nat.le_refl _)
  exact b.mono (by omega)

end Rule30.Quad.Amp
