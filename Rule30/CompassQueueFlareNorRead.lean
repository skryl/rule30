import Rule30.CompassQueueFlareNorSpan

/-! Finite tests recover the source state during the prepared prefix.
Each candidate bounds the cells to query by its own size. Enumeration
terminates on the promised family. The stationary detector needs
no candidates, supplied clock or prior state. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor

def agrees (x y : Row) (r : Int) :=
  ∀ i : Int, -134≤i → i≤2*(r+144) → x i=y i

def reads (x : Row) (p i : Nat) (v : Bool) :=
  i≤depth p ∧ agrees x (sample p i v) (right p i)

private theorem echo {x : Row} {a p i j : Int} (g : Base x a p)
    (h : i<a) (k : j<a) (e : i%143=j%143) : x i=x j := by
  rw [g _ h,g _ k]
  exact Flare.same (by omega)

theorem identifies (m u : Nat) (b : Bool) (h : u≤depth m) (p i : Nat) (v : Bool)
    (e : reads (sample m u b) p i v) : sample m u b=sample p i v := by
  obtain ⟨k,g⟩ := e
  have sx := wall m u b h
  have sy := wall p i v k
  have mx := marker m u b
  have my := marker p i v
  have px : 9≤left m u := by unfold left Back.ahead site;omega
  have py : 9≤left p i := by unfold left Back.ahead site;omega
  have ry : 0≤right p i := by unfold right;omega
  have bound : right m u≤2*(right p i+144) := by
    apply Classical.byContradiction;intro z
    have a : right p i+143<left m u := by
      unfold left Back.ahead site
      unfold right at *
      omega
    have s := echo (i:=right p i) sx (by omega) a (by omega)
    rw [g _ (by omega) (by omega),g _ (by omega) (by omega),my.1,my.2 _ (by omega)] at s
    exact Bool.noConfusion s
  funext j
  by_cases l : 2*(right p i+144)<j
  · rw [mx.2 _ (by omega),my.2 _ (by omega)]
  by_cases r : -134≤j
  · exact g _ r (by omega)
  let q := (j-9)%143-134
  have s : -134≤q ∧ q<9 ∧ j%143=q%143 := by unfold q;omega
  rw [echo sx (by omega) (by omega) s.2.2,g q s.1 (by omega)]
  exact (echo sy (by omega) (by omega) s.2.2).symm

private theorem coming (m u : Nat) (h : u≤depth m) :
    first (sample m u true) (128+209*depth m-u) := by
  apply later
  rw [Nat.add_sub_of_le (by omega : u≤128+209*depth m)]
  exact firstHit m

theorem decoded (m : Nat) (b : Bool) {u : Nat} (h : u≤depth m) (p i : Nat) (v : Bool) :
    reads (sample m u b) p i v ↔ p=m ∧ i=u ∧ v=b := by
  constructor
  · intro e
    have k := e.1
    have g := identifies _ _ _ h _ _ _ e
    have r : right m u=right p i := by
      have f := marker m u b
      rw [g] at f
      exact f.unique (marker p i v)
    cases b <;> cases v
    · have l : p=m := by
        rcases Nat.lt_trichotomy m p with f|f|f
        · exact False.elim (separate h k f r g)
        · exact f.symm
        exact False.elim (separate k h f r.symm g.symm)
      exact ⟨l,by subst p;unfold right at r;omega,rfl⟩
    · have f : ¬rings (sample m u false) := unheard (suppressed m) _
      rw [g] at f
      exact False.elim (f (coming _ _ k).rings)
    · have f := coming _ _ h
      rw [g] at f
      exact False.elim (unheard (suppressed p) i f.rings)
    have f := coming _ _ h
    rw [g] at f
    have s := f.unique (coming _ _ k)
    unfold right depth at *
    exact ⟨by omega,by omega,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨h,fun _ _ _ => rfl⟩

def Reading (x : Row) (s : CTS.Config program) :=
  ∃ m u b, reads x m u b ∧ s=atStep (tape m b) u

theorem source (m : Nat) (b : Bool) {u : Nat} (h : u≤depth m) (s : CTS.Config program) :
    Reading (sample m u b) s ↔ s=atStep (tape m b) u := by
  constructor
  · rintro ⟨p,i,v,e,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (decoded m b h p i v).mp e
    rfl
  rintro rfl
  exact ⟨m,u,b,(decoded m b h ..).mpr ⟨rfl,rfl,rfl⟩,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
