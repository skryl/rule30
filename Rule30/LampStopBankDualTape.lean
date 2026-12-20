import Rule30.LampStopBankDualGate

/-!
A whole first-decrement output bitmap sampled along a fixed
spacetime progression. The readout uses only the input width,
the token index, and the raw orbit.
-/
namespace Rule30.LampStop.Bank.Dual
open TrackSpool
open TrackSpool.Duo (Action advance)
open TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 2300000

def sample (x : Row) (m i : Nat) := run x (tick i) (site m (m-(i+1)))
def raw (x : Row) (m j : Nat) := sample x m (2*j)
def stream (x : Row) (m : Nat) : Nat → Nat → List Bool
  | _,0 => []
  | i,k+1 => sample x m i :: stream x m (i+2) k
def tape (x : Row) (m l : Nat) := stream x m 0 l

theorem index (x : Row) (m i k j : Nat) (e : j<k) :
    (stream x m i k)[j]?=some (sample x m (i+2*j)) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [stream]
    | succ j =>
      rw [stream,List.getElem?_cons_succ,ih _ _ (by omega),
        show i+2+2*j=i+2*(j+1) by omega]

theorem nth (x : Row) (m k j : Nat) (e : j<k) :
    (tape x m k)[j]?=some (raw x m j) := by
  rw [tape,index _ _ _ _ _ e,Nat.zero_add];rfl

variable {x : Row}

theorem stripe (d keep : Bool) (u : List Action) (a : Twin.Bank) (v : List Action)
    (f : Quad.Q → Bool)
    (h : ∀i<cut (u++front d keep a++v).length,x i=Bank.board zero (u++front d keep a++v) f i) :
    stream x (u++front d keep a++v).length u.length a.length=
      (Twin.halve d (scan zero u).lo a).map (Twin.hit d) := by
  induction a generalizing u with
  | nil => rfl
  | cons t a ih =>
    let sel := Twin.hit d t
    let rest := add sel keep :: (front d keep a++v)
    let m := (u++load sel::rest).length
    have eq : u++front d keep (t::a)++v=u++load sel::rest := by
      simp only [front,List.flatMap_cons,block,List.append_assoc,List.cons_append,
        List.nil_append,rest,sel]
    have eq' : u++block d keep t++front d keep a++v=u++load sel::rest := by
      simp only [block,List.append_assoc,List.cons_append,List.nil_append,rest,sel]
    rw [eq] at h ⊢
    have mark := exposed u rest f sel h
    have sz : (u++load sel::rest).length-(u.length+1)=rest.length := by
      rw [List.length_append,List.length_cons];omega
    have restEq := ih (u++block d keep t) (by rw [eq'];exact h)
    rw [eq',show (u++block d keep t).length=u.length+2 by rw [List.length_append];rfl,
      join,token] at restEq
    rw [List.length_cons,stream,sample,sz,Twin.halve,List.map_cons,Pair.retained,restEq]
    exact congrArg (fun s => s :: (Twin.halve d ((scan zero u).lo ^^ sel) a).map (Twin.hit d)) mark

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) {u v : Twin.Bank}

theorem display (e : Ready p q u v x) :
    let d := Twin.axis (p q)
    tape x (count u v) u.length=(Twin.halve d false u).map (Twin.hit d) := by
  have g := stripe (x:=x) (Twin.axis (p q)) (keep p q) [] u (tail p q v) (Pair.stop p q)
    (by rw [List.nil_append,←slots,width];exact e)
  rw [List.nil_append,←slots,width] at g
  exact g

theorem displayed (e : Ready p q u v x) (j : Nat) (r : j<u.length) :
    let d := Twin.axis (p q)
    ((Twin.halve d false u).map (Twin.hit d))[j]?=some (raw x (count u v) j) := by
  dsimp only
  rw [←display p q e];exact nth _ _ _ _ r

end Rule30.LampStop.Bank.Dual
