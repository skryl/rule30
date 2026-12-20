import Rule30.LampStopBorrowToggle

/-!
For every possible continuation to the east, enumerate a few
additional sites. At each step leave the next eastern site free.
The remaining words on the shrinking strip all give the same
effective pair, sufficient for the whole western half-line.
-/
namespace Rule30.LampStop.Borrow.Toggle.Verify
open HiddenTile
open Ruler (frame)

def distinct : List Nat → List Nat
  | [] => []
  | p::s => let r := distinct s; if r.contains p then r else p::r

theorem mem {p : Nat} {s : List Nat} (h : p∈s) : p∈distinct s := by
  induction s with
  | nil => simp at h
  | cons q s ih =>
    rw [distinct]
    rcases List.mem_cons.mp h with rfl|e
    · split
      · rename_i c;simpa using c
      simp
    split
    · exact ih e
    exact List.mem_cons_of_mem _ (ih e)

def options (k p : Nat) := [
  tick (p%2^k)%2^(k-1),
  tick (2^k+p%2^k)%2^(k-1)]

def next (k : Nat) (s : List Nat) := distinct (s.flatMap (options k))
def start (w : Word) (m : Nat) := (List.range (2^m)).map (fun z => 2^24*z+w.bits)

def test (w : Word) (k t : Nat) (s : List Nat) : Nat → Bool
  | 0 => true
  | d+1 =>
    s.all (fun p => canonical (p%4)==w.clock t) &&
      test w (k-1) (t+1) (next k s) d

def verify (w : Word) (m : Nat) :=
  decide (w.bits<2^24 ∧ 0<m) && test w (24+m) 0 (start w m) 24

variable {x : Row} {w : Word} {t k p d m : Nat} {s : List Nat}

theorem successor (h : Strip (frame x t) (-23) k p) (l : p∈s) :
    ∃q∈next k s, Strip (frame x (t+1)) (-23) (k-1) q := by
  rcases h.branch with a|a
  · exact ⟨_,mem (List.mem_flatMap.mpr ⟨_,l,by simp [options]⟩),
      a.next.trim (m:=k-1) (q:=tick (p%2^k)%2^(k-1)) (by omega) rfl⟩
  exact ⟨_,mem (List.mem_flatMap.mpr ⟨_,l,by simp [options]⟩),
    a.next.trim (m:=k-1) (q:=tick (2^k+p%2^k)%2^(k-1)) (by omega) rfl⟩

theorem sound (h : Strip (frame x t) (-23) k p) (l : p∈s)
    (g : d<k) (ok : test w k t s d=true) (u : Nat) (a : t≤u) (b : u<t+d) :
    ∃q : Fin 4,Strip (frame x u) (-23) 2 q.val ∧ canonical q.val=w.clock u := by
  induction d generalizing p s k t with
  | zero => omega
  | succ d ih =>
    rw [test,Bool.and_eq_true] at ok
    by_cases e : t=u
    · subst u
      refine ⟨⟨p%4,Nat.mod_lt _ (by decide)⟩,h.trim (by omega) rfl,?_⟩
      exact beq_iff_eq.mp (List.all_eq_true.mp ok.1 p l)
    obtain ⟨q,m,z⟩ := successor h l
    exact ih z m (by omega) ok.2 (by omega) (by omega)

theorem valid (h : verify w m=true) : w.Valid := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  intro x s
  obtain ⟨p,l,r⟩ := Restart.packed x 1 m
  have a := Pace.join (j:=1) s r h.1.1
  have b : 2^24*p+w.bits∈start w m :=
    List.mem_map.mpr ⟨p,List.mem_range.mpr l,rfl⟩
  intro u v
  have f : Strip (frame x 0) (-23) (24+m) (2^24*p+w.bits) := by
    rw [Ruler.origin];exact a
  exact sound f b (by omega) h.2 u (by omega) (by omega)

end Rule30.LampStop.Borrow.Toggle.Verify
