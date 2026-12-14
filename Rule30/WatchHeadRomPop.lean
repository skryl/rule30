import Rule30.WatchHeadRomBand

/-!
One first clearance deletes one symbol. For any larger address
still in the word, its own first clearance jumps directly to
that suffix. The latter fact will let us locate the terminal
without interpreting the intervening symbols.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadPilot (q)

def Pop (x : Row) (j t : Nat) : Prop :=
  x 12=false ∧ q.touch x (5*j) ∧ q.First x (q.clear (5*(j+1))) t

theorem pop (d : Deck) (j : Nat) (b : Bool) (w : Word) :
    Pop (row d j (b::w)) j (cost j b w) := by
  obtain ⟨a,c,z⟩ := popRank j b w
  refine ⟨empty ..,touch ..,clearance d a c ?_⟩
  rw [z,launch]
  exact Nat.dvd_mul_right ..

theorem afterPop (d : Deck) (j : Nat) (b : Bool) (w : Word) :
    q.after (row d j (b::w)) (cost j b w)=row d (j+1) w := by
  rw [row,tick,(popRank ..).2.2,row]

theorem samePop {x : Row} {i j t u : Nat} (h : Pop x i t) (g : Pop x j u) :
    i=j ∧ t=u := by
  have e := q.unique h.2.1 g.2.1
  have p : i=j := by omega
  subst j
  exact ⟨rfl,q.firstUnique h.2.2 g.2.2⟩

theorem delay (j : Nat) (b : Bool) (w : Word) :
    j<cost j b w ∧ cost j b w+scale j≤scale (j+1) := by
  have z := digits b w.head?
  have a : 5*j<scale j := Nat.lt_two_pow_self
  rw [cost,grow]
  refine ⟨Nat.lt_of_lt_of_le (by omega : j<scale j) (Nat.le_mul_of_pos_right _ (by omega)),?_⟩
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem skip (j n : Nat) (w : Word) (h : n≤w.length) :
    launch (j+n) (w.drop n)+scale j≤launch j w+scale (j+n) ∧
      launch j w≤launch (j+n) (w.drop n) ∧
      (0<n → launch j w<launch (j+n) (w.drop n)) := by
  induction n generalizing j w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have f := ih (j+1) w (by simpa using h)
      have e := popRank j b w
      have l := delay j b w
      rw [show j+(n+1)=j+1+n by omega,List.drop_succ_cons]
      omega

theorem jump (d : Deck) (j n : Nat) (w : Word) (p : 0<n) (h : n≤w.length) :
    ∃ t, t<scale (j+n) ∧ q.First (row d j w) (q.clear (5*(j+n))) t ∧
      q.after (row d j w) t=row d (j+n) (w.drop n) := by
  obtain ⟨z,_,f⟩ := skip j n w h
  have u := f p
  let t := launch (j+n) (w.drop n)-launch j w
  have e : launch j w+t=launch (j+n) (w.drop n) := by unfold t;omega
  have a := positive j
  refine ⟨t,by omega,clearance d (by omega) (by omega) ?_,?_⟩
  · rw [e,launch]
    exact Nat.dvd_mul_right ..
  rw [row,tick,e,row]

end Rule30.HeadRom
