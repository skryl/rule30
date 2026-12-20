import Rule30.BlankCodeRead

/-!
If two or more copies are still present once 2t > B+4, the
tick-seven row must consist of exactly two short copies. A
finite inverse scan excludes every such pair, for all gaps.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

theorem second_high (e : Edge x b) : run x 7 (b-7+1)=true := by
  obtain ⟨i,j,r⟩ := Back.edge7 e
  have a := word_bit (run x 7) (b-7) (show 1<11 by decide)
  rw [r] at a
  have all : ∀i : Fin 3,∀j : Fin 8, (Back.candidate i j).testBit 1=true := by decide +kernel
  rw [all] at a
  exact a.symm

theorem Repeated.sharp (f : Whole x b c) (age : 17≤t)
    (a : Repeated (run x t) (b-↑t)) : 2*(t:Int)≤c-b+5 := by
  by_cases late : c-b+5<2*(t:Int)
  · obtain ⟨S,⟨i,v,h⟩,m,p,q,z⟩ := (schedule f.first f.finite.steady age).mp a
    have hit : Used m (fromEdge (run x 7) (b-7)) :=
      ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact (f.first.after 7).1⟩
    obtain ⟨d,l⟩ := hit.last
    have le := l.hi
    have pos : 1≤d := by
      obtain ⟨k,s,r,u⟩ := q.locate l (second_high f.first)
      by_cases h : 0<k
      · have := z _ _ q.first s h
        omega
      omega
    have lim (j : Int) (s : S j) : b-7+j+d≤c+7 := by
      have r := q.matchAt _ s _ l.lo l.hi
      rw [Bool.true_and,show run x 7 (b-7+d)=true from l.on] at r
      by_cases g : c+7<b-7+j+d
      · rw [(f.after 7).ends _ g] at r;contradiction
      omega
    have lo := z _ _ q.first h v
    have hi := lim _ h
    have unique (j : Int) (s : S j) (g : 0<j) : j=i := by
      have u := z _ _ q.first s g
      have r := lim _ s
      by_cases w : j<i
      · have := z _ _ s h w
        omega
      by_cases w : i<j
      · have := z _ _ h s w
        omega
      omega
    have bound : c+7≤b-7+i+10 := by
      obtain ⟨j,s,_,u⟩ := q.locate l (r:=(c+7)-(b-7)) (by
        rw [show b-7+(c+7-(b-7))=c+7 by omega]
        exact (f.after 7).high)
      by_cases e : 0<j
      · have := unique j s e;omega
      omega
    have g : b-7+11+↑(i-11).toNat=b-7+i := by omega
    have ws := (q.resize l (z.weaken (n:=m+2*(t-7)) (m:=11) (by omega)) (by omega)).1
    exfalso
    apply Back.no_pair f (i-11).toNat (by omega)
    · intro j r
      rw [show b-7+11+↑j=b-7+(11+↑j) by omega]
      cases val : run x 7 (b-7+(11+↑j))
      · rfl
      obtain ⟨u,s,o,p⟩ := q.locate l val
      have := unique u s (by omega)
      omega
    intro j r
    rw [g,ws.matchAt _ h _ (by omega) (by omega),Bool.true_and]
  omega

end Rule30.BlankCode
