import Rule30.ForwardLoomBeamShift

/-! A trial with one earlier station changed. The receiver cannot
start a detector before the changed bit arrives, even when the
4096 samples straddle the diagnostic edit or its arrival. -/
namespace Rule30.ForwardLoom.Beam
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine

def Silent (f : Feed) (i : Phase) (n : Nat) :=
  ∀k,k<n → ¬active (f k) (state f 0 i k)

variable {y : Row} {f : Feed} {i : Phase} {w p r n u t k : Nat}

theorem Silent.off (m : Silent f i n) (g : Bounded y)
    (h : Selvedge.Ready y f i n) (w p t : Nat) :
    ¬found (source y w p) t ∧ ¬detector.fires (run (source y w p) t) := by
  rw [(starts g h _ _ _).1,(starts g h _ _ _).2]
  have z : ¬dates f i n (dist w p) t := by
    rintro ⟨_,_,j,q,_,e⟩
    exact m _ q e
  exact ⟨z,z⟩

theorem opening (g : Bounded y) (h : Selvedge.Ready y f i n)
    (m : Silent f i n) (q : r≤p) (l : k<n) (e : u=period*(k+1))
    (b : u+4964≤w) (v : ∀j : Fin 10,run (target y u) (700+j.val) sensor=false)
    (z : t<arrive w p u) :
    ¬vertical (trial y w p r u) t ∧ ¬detector.fires (trial y w p r u t) := by
  have no : ¬vertical (trial y w p r u) t := by
    intro a
    by_cases d : t+4971<arrive w p u
    · apply (m.off g h w p t).1
      intro j c
      rw [←prior y w u q (by omega)]
      exact a j c
    by_cases c : arrive w p u≤t+3386
    · let s := arrive w p u+700-t
      obtain ⟨j,jh⟩ := high s
      rw [←a _ (by unfold s;omega),
        show t+(s+j.val)=arrive w p u+(700+j.val) by unfold s;omega,
        later g q _ _ (by unfold sensor;omega),v] at jh
      contradiction
    let s := t+486-(dist w p+anchor k)
    have f1 : t+486=dist w p+(anchor k+s) := by
      unfold s anchor
      unfold arrive at d
      unfold period at *
      omega
    have f2 : t+587=dist w p+(anchor k+(s+101)) := by omega
    have f3 : s+101≤9500 := by
      unfold arrive at c
      unfold anchor at f1
      unfold period at *
      omega
    have lc : k<Selvedge.count n := Nat.lt_of_lt_of_le l (Selvedge.fits n)
    have a1 := a 486 (by decide)
    have a2 := a 587 (by decide)
    rw [show beat 0 486=false by decide,prior _ _ _ q (by omega),f1,run_add,
      (arrives g w p).1,h.hears _ _ lc (by omega)] at a1
    rw [show beat 0 587=true by decide,prior _ _ _ q (by omega),f2,run_add,
      (arrives g w p).1,h.hears _ _ lc f3] at a2
    have a3 := (drop _ _ _ a1 a2).1
    rw [Selvedge.kept _ _ _ _ (by omega),Selvedge.quiet,if_pos l] at a3
    exact m k l a3
  refine ⟨no,?_⟩
  by_cases a : t<launch w p r u
  · rw [trial,if_pos a]
    exact (m.off g h w p t).2
  rw [event _ _ _ _ _ (by omega)]
  intro c
  apply no
  intro j cj
  rw [event _ _ _ _ _ (by omega),show t+j-launch w p r u=t-launch w p r u+j by omega]
  exact confirmed c j cj

end Rule30.ForwardLoom.Beam
