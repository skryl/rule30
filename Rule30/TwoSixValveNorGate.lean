import Rule30.TwoSixValveNorToggle

/-!
Two additional copies initialize both scratch rays from the same
reference. No particular reference value is required. Relative
to that value the output is NOR, independent of all old scratch
contents, and previous input and output taps stay intact.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Track (Line Found)

def nor (x y : Bool) := !(x || y)
def bit (s : Board) (a r i : Nat) := cell s a i ^^ cell s a r

def Gate (s : Board) (z : Line) (i r x y a b : Nat) :=
  ∃ t u, Send s z i r a t ∧ Send s z (i+1) r t u ∧ Triple s z i r x y u b

structure Built (s : Board) (i r x y a b : Nat) : Prop where
  old : ∀ j, j<i → cell s b j=cell s a j
  clean : bit s b r i=false
  out : bit s b r (i+1)=nor (bit s a r x) (bit s a r y)
  timing : a+7*2^i≤b ∧ b≤a+12*2^i

variable {s : Board} {z : Line} {i r x y a b c n : Nat}

theorem gate (h : Calibrated s) (f : Found s n z) (w : i+1<n)
    (l : r<i) (u : x<i) (v : y<i) (a : Nat) : ∃ b, Gate s z i r x y a b := by
  obtain ⟨t,g⟩ := send h f (by omega : i<n) l a
  obtain ⟨p,k⟩ := send h f w (by omega : r<i+1) t
  obtain ⟨_,m⟩ := triple h f (by omega : i<n) l u v p
  exact ⟨_,_,_,g,k,m⟩

theorem Gate.unique (e : Gate s z i r x y a b) (d : Gate s z i r x y a c) : b=c := by
  obtain ⟨_,_,p,q,t⟩ := e
  obtain ⟨_,_,p',q',t'⟩ := d
  rw [←p.unique p'] at q'
  rw [←q.unique q'] at t'
  exact t.unique t'

theorem Gate.built (h : Calibrated s) (f : Found s n z) (w : i+1<n)
    (l : r<i) (u : x<i) (v : y<i) (e : Gate s z i r x y a b) :
    Built s i r x y a b := by
  obtain ⟨t,p,g,d,k⟩ := e
  have m := g.result h f (by omega) l
  have j := d.result h f w (by omega)
  have same (q : Nat) (e : q<i) : cell s p q=cell s a q :=
    (j.old _ (by omega)).trans (m.old _ e)
  have init : cell s p i=cell s p r := by rw [j.old _ (by omega),m.wire,same _ l]
  have zero : cell s p (i+1)=cell s p r := by rw [j.wire,m.old _ l,same _ l]
  have c := k.toggle h f (by omega) l u v init
  refine ⟨fun q e => (c.old _ (by omega)).trans (same q e),?_,?_,?_⟩
  · rw [bit,c.old _ (Nat.le_refl _),c.old _ (by omega),init,Bool.xor_self]
  · rw [bit,c.out,zero,c.old _ (by omega : r≤i),equal,same _ l,same _ u,same _ v]
    exact (show ∀ a x y : Bool, ((a ^^ allSame a x y) ^^ a)=nor (x ^^ a) (y ^^ a)
      by decide) _ _ _
  have p0 := m.bound
  have p1 := j.bound
  rw [Nat.pow_succ] at p1
  rw [c.time];split <;> omega

theorem Built.previous (e : Built s i r x y a b) (l : r<i) {j : Nat} (g : j<i) :
    bit s b r j=bit s a r j := by rw [bit,bit,e.old _ l,e.old _ g]

end Rule30.Two.Six.Valve.Nor
