import Rule30.ForwardLoomSeamBorder

/-! The two sets of sampled sites suffice even after the terminal
clock has taken over and the right word keeps growing. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def scan (x : Row) (s : Nat) : Nat → Word
  | 0 => []
  | i+1 =>
    let u := scan x s i
    if outside x s u then u else u++[probe x s u]

def savedWord (x : Row) (m : Nat) :=
  let t := spanTo x (20*m)
  scan x t (t/20)

def decode (x : Row) (m : Nat) :=
  if more (west x) then read x m else node false (pile (tally (savedWord x m)))

variable {u : Word} {q : Bool} {n : Nat}

theorem Prefix.scanned (h : Prefix u q n) (v : Word) {s : Nat} (l : 20*u.length≤s) :
    scan (seen u v s) s u.length=u := by
  induction h generalizing v with
  | empty => rfl
  | @snoc u q n b h e ih =>
    rw [List.length_append,List.length_singleton] at l
    rw [List.length_append,List.length_singleton,scan]
    have a : seen (u++[b]) v s=seen u (b::v) s := by
      rw [seen,seen,List.append_assoc,List.singleton_append]
    rw [a,ih _ (by omega),h.openSlot _ (by omega),if_neg (by decide),
      h.readBit _ (by unfold readTime;omega)]
    rfl

theorem Prefix.before (h : Prefix u q n) (v : Word) (m : Nat) :
    decode (frameAt u v) m=read (frameAt u v) m := by
  obtain ⟨_,_,f⟩ := h.station
  rw [decode,frameAt,seen,(f v).eq,located,extra,if_pos rfl]

theorem Prefix.finalBit (h : Prefix u true n) {s : Nat} (l : total u≤s) :
    scan (run (seed u) s) s (u.length+1)=complete u := by
  have t := h.scanned [] (s:=s) (by unfold total at l;omega)
  have i := h.openSlot [] (s:=s) (by unfold total at l;omega)
  have j := h.readBit [] (s:=s) (by unfold readTime;unfold total at l;omega)
  rw [seen,List.append_nil] at t i j
  rw [scan,t,i,if_neg (by decide),j];rfl

theorem Prefix.allLater (h : Prefix u true n) {s : Nat} (l : total u≤s) :
    scan (run (seed u) s) s (s/20)=complete u := by
  suffices a : ∀k, u.length+1≤k → k≤s/20 →
      scan (run (seed u) s) s k=complete u by
    exact a _ (by unfold total at l;omega) (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro r;omega
  | succ k ih =>
    intro r e
    by_cases a : k=u.length
    · rw [a,h.finalBit l]
    rw [scan,ih (by omega) (by omega),h.endCheck (by unfold total;omega),if_pos rfl]

end Rule30.ForwardLoom.Seam
