import Rule30.LampStopBorrowToggleLink
import Rule30.HiddenTileBirchFeed

/-!
Compare two inverse strips of width 24. Equality of this entire
western predecessor and of each effective pair where the inverse
enters the remaining data implies compatibility for every suffix.
-/
namespace Rule30.LampStop.Borrow.Toggle.Pair
open HiddenTile.Restart (under ladder rewind)
open HiddenTile.Birch (sameRewind sameLadder)

def edge (z : Bool × Bool) := (z.1,z.1 || z.2)
def raw (w : Word) (i : Nat) := w.bits.testBit (23-i)
def endAt (a c : Word) (t : Nat) :=
  edge (ladder (a.clock t) (rewind a.clock (t+1) (23-t) (raw c)) 24)

def agrees (a b c d : Word) :=
  (List.range 24).all fun i =>
    rewind a.clock 0 24 (raw c) i == rewind b.clock 0 24 (raw d) i &&
    endAt a c i == endAt b d i

variable {a b c d : Word} {x y : Row} {v w : Nat → Bool} {p q : Nat}

theorem matchesRaw (h : HiddenTile.Strip x (-23) 24 c.bits) (i : Nat)
    (l : i<24) : x (1-↑i-1)=raw c i := by
  rw [raw,←h _ (by omega)]
  congr 1
  omega

theorem extend (e : edge (ladder p v 24)=edge (ladder q w 24))
    (s : ∀i,24≤i → v i=w i) (i : Nat) (l : 24≤i) :
    ladder p v (i+1)=ladder q w (i+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero =>
    have f (u r : Bool × Bool) (a : Bool) (h : edge u=edge r) :
        HiddenTile.Station.prepend u a=HiddenTile.Station.prepend r a := by
      simp only [edge,Prod.mk.injEq] at h
      unfold HiddenTile.Station.prepend
      rw [h.2,h.1]
    change HiddenTile.Station.prepend (ladder p v 24) (v 24)=HiddenTile.Station.prepend (ladder q w 24) (w 24)
    rw [s _ (by decide)]
    exact f _ _ _ e
  | succ k ih =>
    change HiddenTile.Station.prepend (ladder p v (24+k+1)) (v (24+k+1))=
      HiddenTile.Station.prepend (ladder q w (24+k+1)) (w (24+k+1))
    rw [ih (by omega),s _ (by omega)]

theorem boundary (h : ∀i,i<24 → v i=raw c i) (r m : Nat) (l : r+m+1=24) :
    edge (ladder (a.clock r) (rewind a.clock (r+1) m v) 24)=endAt a c r := by
  rw [endAt,show 23-r=m by omega]
  exact congrArg edge (sameLadder _ _ (fun i z => sameRewind _ _ _ _ (fun k f => h k (by omega))))

theorem synchronized (good : agrees a b c d=true)
    (f : ∀i,i<24 → v i=raw c i) (g : ∀i,i<24 → w i=raw d i)
    (s : ∀i,24≤i → v i=w i) (r m : Nat) (l : r+m=24) :
    ∀i, 24≤i → rewind a.clock r m v i=rewind b.clock r m w i := by
  induction m generalizing r with
  | zero => exact s
  | succ m ih =>
    have e := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp good r (List.mem_range.mpr (by omega)))).2
    intro i z
    rw [rewind,rewind]
    apply congrArg Prod.fst
    apply extend _ (ih (r+1) (by omega)) i z
    rw [boundary f _ _ (by omega),boundary g _ _ (by omega),e]

theorem link (good : agrees a b c d=true) : Link a b c d := by
  intro x y h k s i l
  rw [plant,plant,if_pos l,if_pos l,under,under]
  by_cases z : (1-↑(24:Nat)-i-1:Int).toNat<24
  · rw [sameRewind (v:=raw c) _ _ _ _ (fun j u => matchesRaw h _ (by omega)),
      sameRewind (c:=b.clock) (v:=raw d) _ _ _ (fun j u => matchesRaw k _ (by omega))]
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp good _ (List.mem_range.mpr z))).1
  exact synchronized good (matchesRaw h) (matchesRaw k)
    (fun j u => s _ (by omega)) _ _ rfl _ (by omega)

end Rule30.LampStop.Borrow.Toggle.Pair
