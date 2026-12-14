import Rule30.Interleave
import Rule30.TappedPhysical

/-!
Every four-tap controller executes a definite 12-bit program. Its whole
infinite state sequence agrees with a 42-site binary implementation on
blank tails. The extraction uses only the first eight transitions of
the four taps. The local register always starts in its actual state.
-/
namespace Rule30.Ruler.Tapped
open CoupledCPU CoupledCPU.Interleave

private theorem anti_mod {f : Stream} {d : Nat} (h : Anti f d) (n : Nat) :
    f n = f (n%(d+d)) := by
  have go (k j : Nat) : f (k+(d+d)*j) = f k := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,h.double,ih]
  have p := go (n%(d+d)) (n/(d+d))
  rwa [Nat.mod_add_div] at p

private theorem change_mod {f : Stream} {d : Nat} (h : Anti f d) (n : Nat) :
    change f n = change f (n%d) := by
  have go (k j : Nat) : change f (k+d*j) = change f k := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,h.same,ih]
  have p := go (n%d) (n/d)
  rwa [Nat.mod_add_div] at p

namespace Tracks
variable (q : Tracks)

def ab (a b : Bool) := if q.v a.toNat = b then a.toNat else a.toNat+2
def abd (a b d : Bool) := if q.w (q.ab a b) = d then q.ab a b else q.ab a b+4

theorem ab_at (a b : Bool) : q.ab a b < 4 ∧ q.u (q.ab a b)=a ∧ q.v (q.ab a b)=b := by
  have lt : a.toNat < 2 := by cases a <;> decide
  have lo : q.u a.toNat = a := by rw [lowX];cases a <;> rfl
  rw [ab]
  split
  · exact ⟨by omega,lo,by assumption⟩
  rename_i ne
  exact ⟨by omega,(q.flipU.double a.toNat).trans lo,(q.flipV a.toNat).trans
    ((show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ ne)⟩

theorem abd_at (a b d : Bool) :
    q.abd a b d < 8 ∧ q.u (q.abd a b d)=a ∧ q.v (q.abd a b d)=b ∧
    q.w (q.abd a b d)=d := by
  obtain ⟨lt,p,r⟩ := q.ab_at a b
  rw [abd]
  split
  · exact ⟨by omega,p,r,by assumption⟩
  rename_i ne
  refine ⟨by omega,?_,(q.flipV.double _).trans r,(q.flipW _).trans
    ((show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ ne)⟩
  exact (q.flipU.double (q.ab a b + 2)).trans ((q.flipU.double _).trans p)

theorem same4 {n m : Nat} (a : q.u n=q.u m) (b : q.v n=q.v m) : n%4=m%4 := by
  rw [lowX,lowX,decide_eq_decide] at a
  rw [anti_mod q.flipV n,anti_mod q.flipV m] at b
  change q.v (n%4)=q.v (m%4) at b
  by_cases e : n%4=m%4
  · exact e
  rcases (show n%4=m%4+2 ∨ m%4=n%4+2 by omega) with l|r
  · rw [l,q.flipV] at b;simp at b
  rw [r,q.flipV] at b;simp at b

theorem same8 {n m : Nat} (a : q.u n=q.u m) (b : q.v n=q.v m) (d : q.w n=q.w m) :
    n%8=m%8 := by
  have p := q.same4 a b
  rw [anti_mod q.flipW n,anti_mod q.flipW m] at d
  change q.w (n%8)=q.w (m%8) at d
  by_cases e : n%8=m%8
  · exact e
  rcases (show n%8=m%8+4 ∨ m%8=n%8+4 by omega) with l|r
  · rw [l,q.flipW] at d;simp at d
  rw [r,q.flipW] at d;simp at d

def g (a b : Bool) := change q.w (q.ab a b)
def h (x : Register) (b : Bool) := change q.z (q.abd x.1 b x.2)
def program : Op :=
  CoupledCPU.compile (fun p => q.g p.1 p.2) (fun p c => q.h (p.1,c) p.2)
def logical (n : Nat) : State := ((q.u n,q.w n),(q.v n,q.z n))

theorem g_at (n : Nat) : q.g (q.u n) (q.v n)=change q.w n := by
  obtain ⟨lt,a,b⟩ := q.ab_at (q.u n) (q.v n)
  rw [g,change_mod q.flipW n,← q.same4 a b,Nat.mod_eq_of_lt lt]

theorem h_at (n : Nat) : q.h (q.u n,q.w n) (q.v n)=change q.z n := by
  obtain ⟨lt,a,b,d⟩ := q.abd_at (q.u n) (q.v n) (q.w n)
  unfold h
  rw [change_mod q.z8 n,← q.same8 a b d,Nat.mod_eq_of_lt lt]

theorem executes (n : Nat) :
    Interleave.next q.program (q.logical n)=q.logical (n+1) := by
  rw [program,logical,programmed q.g q.h]
  dsimp only
  rw [q.g_at,q.h_at,logical,q.flipU,q.lowY,change,change]
  simp [Bool.xor_assoc]

theorem runs (n : Nat) : pace q.program (q.logical 0) n = q.logical n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pace_succ,ih,q.executes]

def replica := Interleave.patch q.program (q.logical 0)

theorem bank (n : Nat) :
    Seen (run q.replica (1024*n)) (1024*n) q.program (q.logical n) := by
  have h := (placed q.program (q.logical 0)).forever n
  rw [q.runs,Int.zero_add] at h
  simpa [replica] using h

end Tracks

theorem physical_match (e : Engine) (i t n : Nat) :
    let q := wires e i t
    let s := Interleave.read (run q.replica (1024*n)) (1024*n)
    value s.1=X e i q.code (row e i t n) ∧ value s.2=Y e i q.code (row e i t n) := by
  dsimp only
  rw [((wires e i t).bank n).report]
  exact ⟨rfl,rfl⟩

end Rule30.Ruler.Tapped
