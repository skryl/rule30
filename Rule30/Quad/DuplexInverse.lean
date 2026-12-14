import Rule30.Quad.DuplexStock

/-!
The preimage scan synchronizes within a single period for each
phase of this wall. A requested supply at the end of the program
therefore requires a finite patch initially, with one fixed absolute
background for programs of all lengths.
-/
namespace Rule30.Quad.Duplex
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

set_option maxRecDepth 16000 in
private theorem sync (r : Fin 22) (b c : Bool) :
    let k := 31*r.val
    recover (phase (r.val+1) >>> k) 31 b c=
      ((phase r.val).testBit k,(phase r.val).testBit (k+1)) := by
  decide +revert +kernel

private theorem previous
    (h : Below (frame x 1) (frame (wall j) (t+1)) (i+31*↑(t+1:Nat)))
    (a : (i-j)%2779=0) (r : t<22) :
    Below x (frame (wall j) t) (i+31*↑t) := by
  have b : Has (frame x 1) (i+31*↑t) 31 (phase (t+1) >>> (31*t)) := by
    intro k hk
    rw [Nat.testBit_shiftRight,readPhase (t:=t+1) a (by omega) _ (by omega),
      h _ (by omega)]
    congr 1;omega
  have eq := (backPair b).trans (sync ⟨t,r⟩ _ _)
  have e := readPhase (t:=t) a (Nat.le_of_lt r)
  change (x (i+31*↑t),x (i+31*↑t+1))=
    ((phase t).testBit (31*t),(phase t).testBit (31*t+1)) at eq
  rw [e _ (by omega),e _ (by omega),
    show i+↑(31*t:Nat)=i+31*↑t by omega,
    show i+↑(31*t+1:Nat)=i+31*↑t+1 by omega] at eq
  rw [add] at h
  exact (h.mono (by omega)).back (congrArg Prod.fst eq) (congrArg Prod.snd eq)

private theorem reverse (h : Below (frame x t) (frame (wall j) t) (i+31*↑t))
    (a : (i-j)%2779=0) (r : t≤22) :
    Below x (wall j) i := by
  induction t with
  | zero =>
    rw [origin,origin] at h
    simpa using h
  | succ t ih =>
    rw [add x] at h
    exact ih (previous h a (by omega)) (by omega)

theorem wall_back (h : Below (frame x 22) (wall (j-36)) (j-36-2779*(↑n+1))) :
    Below x (wall j) (j-2779*(↑(n+1:Nat)+1)) := by
  have c : frame (wall j) 22=wall (j-36) := by
    rw [show (22:Nat)=11+11 by decide,add,wall_pass,wall_pass,show j-18-18=j-36 by omega]
  rw [←c] at h
  exact reverse (t:=22) (h.mono (by omega)) (by omega) (by decide)

end Rule30.Quad.Duplex
