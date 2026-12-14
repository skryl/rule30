import Rule30.TransitLagMask
import Rule30.CaptureRelation

/-!
The 2ⁿ single-lag tests at level n are a Boolean linear basis on
n-bit words. The coefficients are fixed before reading the actual word.
Combining the observations is a linear readout.
-/
namespace Rule30.Transit.Lag
open Time (Line Degree change diff)
open Ruler.Tapped.Flow (Bits Digital word bit_word)
open Capture.Relation (delta)

private theorem read_zero (w : List Bool) (t : Nat) :
    read w (fun _ => false) t = false := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih => simp [read,ih]

theorem read_diff (w : List Bool) (f : Line) (n : Nat) :
    diff (read w f) n = read w (diff f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Time.diff,ih,Time.diff]
    clear ih
    generalize diff f n=u
    funext t
    induction w generalizing t with
    | nil => rfl
    | cons b w hw =>
      simp only [read,change]
      rw [← hw (t+1)]
      exact (show ∀ a b c d e : Bool, (((a && b) ^^ d) ^^ ((a && c) ^^ e)) =
        ((a && (b ^^ c)) ^^ (d ^^ e)) by decide) _ _ _ _ _

theorem unique {f : Line} {d : Nat} (top : ∀ t, diff f d t=true)
    {v w : List Bool} (vl : v.length=d+1) (wl : w.length=d+1)
    (eq : read v f=read w f) : v=w := by
  induction d generalizing f v w with
  | zero =>
    obtain ⟨a,u,hu,rfl⟩ := decompose v vl
    obtain ⟨b,z,hz,rfl⟩ := decompose w wl
    have t : f 0=true := top 0
    rw [List.length_eq_zero_iff.mp hu,List.length_eq_zero_iff.mp hz] at eq ⊢
    have e : a=b := by simpa [lift_read,read,t] using congrFun eq 0
    rw [e]
  | succ d ih =>
    obtain ⟨a,u,hu,rfl⟩ := decompose v vl
    obtain ⟨b,z,hz,rfl⟩ := decompose w wl
    have t : diff f (d+1) = fun _ => true := funext top
    have q := congrArg (fun g : Line => diff g (d+1) 0) eq
    have e : a=b := by
      have u0 : change (fun _ => true) = fun _ => false := rfl
      simpa [read_diff,t,lift_read,u0,read_zero] using q
    subst b
    have l : read u (change f) = read z (change f) := by
      funext k
      have p := congrFun eq k
      rwa [lift_read,lift_read,Bool.xor_right_inj] at p
    rw [ih (fun k => by rw [← Time.diff_one];exact top k) hu hz l]

variable {f g : Bits}

theorem top (q : Digital g) (n t : Nat) : diff (delta g n) (2^n-1) t=true := by
  have e : delta g n = change (fun k => g k n) := by
    funext k
    exact Bool.xor_comm _ _
  have pos := Nat.two_pow_pos n
  rw [e,← Time.diff_one,show 2^n-1+1=2^n by omega,Time.frobenius]
  change (g (t+2^n) n ^^ g t n) = true
  rw [q];simp

def stream (f : Bits) (n : Nat) (h : List Bool → Bool) : Line :=
  fun t => h (word (f t) n)

theorem low (p : Digital f) (n : Nat) (h : List Bool → Bool) :
    Degree (stream f n h) (2^n-1) := by
  apply Time.Repeat.cap
  intro t
  rw [stream,stream,word,word]
  congr 2
  funext i
  simpa only [Nat.mul_one] using p.stable i.isLt t 1

def weights (f g : Bits) (n : Nat) (h : List Bool → Bool) :=
  solve (delta g n) (stream f n h) (2^n-1)

/-- One mask for all possible starting times and all input words. -/
theorem basis (p : Digital f) (q : Digital g) (n : Nat) (h : List Bool → Bool) :
    let w := weights f g n h
    w.length=2^n ∧ read w (delta g n)=stream f n h ∧
      ∀ v, v.length=2^n → read v (delta g n)=stream f n h → v=w := by
  have pos := Nat.two_pow_pos n
  have l : (weights f g n h).length=2^n := by rw [weights,solve_length];omega
  have c : read (weights f g n h) (delta g n)=stream f n h :=
    correct (top q n) (low p n h)
  exact ⟨l,c,fun _ len eq => unique (top q n) (by omega) (by omega) (eq.trans c.symm)⟩

end Rule30.Transit.Lag
