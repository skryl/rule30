import Rule30.LampStopQuint
import Rule30.HiddenTileBirchFeed

/-!
A comparison of two inverse cards. Equal fourteen-cell prefixes and
equal border traces on their western edges make the entire input west
identical for arbitrary common continuations.
-/
namespace Rule30.LampStop.Quint
open Borrow.Toggle (Word)
open HiddenTile (Strip)

def Link (a b c d : Word) :=
  ∀(j : Int) (x y : Row), Strip x (j-4-13) 14 c.bits → Strip y (j-4-13) 14 d.bits →
  (∀i,i<j-4-13 → x i=y i) → ∀i,i<j-13 → plant j a x i=plant j b y i

namespace Bridge
open HiddenTile.Restart (under ladder rewind)
open HiddenTile.Birch (sameRewind sameLadder)

def edge (z : Bool × Bool) := (z.1,z.1 || z.2)
def raw (w : Word) (i : Nat) := w.bits.testBit (13-i)
def endAt (a c : Word) (t : Nat) :=
  edge (ladder (a.clock t) (rewind a.clock (t+1) (9-t) (raw c)) 14)

def agrees (a b c d : Word) :=
  ((List.range 14).all fun i =>
    rewind a.clock 0 10 (raw c) i == rewind b.clock 0 10 (raw d) i) &&
  (List.range 10).all fun i => endAt a c i == endAt b d i

variable {a b c d : Word} {x y : Row} {v w : Nat → Bool} {p q : Nat}

theorem matchesRaw {j : Int} (h : Strip x (j-4-13) 14 c.bits) (i : Nat)
    (l : i<14) : x (j-3-↑i-1)=raw c i := by
  rw [raw,←h _ (by omega)]
  congr 1
  omega

theorem extend (e : edge (ladder p v 14)=edge (ladder q w 14))
    (s : ∀i,14≤i → v i=w i) (i : Nat) (l : 14≤i) :
    ladder p v (i+1)=ladder q w (i+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero =>
    have f (u r : Bool × Bool) (a : Bool) (h : edge u=edge r) :
        HiddenTile.Station.prepend u a=HiddenTile.Station.prepend r a := by
      simp only [edge,Prod.mk.injEq] at h
      unfold HiddenTile.Station.prepend
      rw [h.2,h.1]
    change HiddenTile.Station.prepend (ladder p v 14) (v 14)=HiddenTile.Station.prepend (ladder q w 14) (w 14)
    rw [s _ (by decide)]
    exact f _ _ _ e
  | succ k ih =>
    change HiddenTile.Station.prepend (ladder p v (14+k+1)) (v (14+k+1))=
      HiddenTile.Station.prepend (ladder q w (14+k+1)) (w (14+k+1))
    rw [ih (by omega),s _ (by omega)]

theorem boundary (h : ∀i,i<14 → v i=raw c i) (r m : Nat) (l : r+m+1=10) :
    edge (ladder (a.clock r) (rewind a.clock (r+1) m v) 14)=endAt a c r := by
  rw [endAt,show 9-r=m by omega]
  exact congrArg edge (sameLadder _ _ (fun i z => sameRewind _ _ _ _ (fun k f => h k (by omega))))

theorem synchronized (good : agrees a b c d=true)
    (f : ∀i,i<14 → v i=raw c i) (g : ∀i,i<14 → w i=raw d i)
    (s : ∀i,14≤i → v i=w i) (r m : Nat) (l : r+m=10) :
    ∀i, 14≤i → rewind a.clock r m v i=rewind b.clock r m w i := by
  induction m generalizing r with
  | zero => exact s
  | succ m ih =>
    have e := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 r (List.mem_range.mpr (by omega)))
    intro i z
    rw [rewind,rewind]
    apply congrArg Prod.fst
    apply extend _ (ih (r+1) (by omega)) i z
    rw [boundary f _ _ (by omega),boundary g _ _ (by omega),e]

theorem link (good : agrees a b c d=true) : Link a b c d := by
  intro j x y h k s i l
  rw [plant,plant,if_pos l,if_pos l,under,under]
  by_cases z : (j-3-↑(10:Nat)-i-1:Int).toNat<14
  · rw [sameRewind (v:=raw c) _ _ _ _ (fun j u => matchesRaw h _ (by omega)),
      sameRewind (c:=b.clock) (v:=raw d) _ _ _ (fun j u => matchesRaw k _ (by omega))]
    exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 _ (List.mem_range.mpr z))
  exact synchronized good (matchesRaw h) (matchesRaw k)
    (fun j u => s _ (by omega)) _ _ rfl _ (by omega)

end Bridge
end Rule30.LampStop.Quint
