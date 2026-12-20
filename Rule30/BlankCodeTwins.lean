import Rule30.BlankCodeSolid

/-!
In the last two potentially exceptional ticks, only two short,
identical clusters can fit back at age seven.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}


def Twins (y : Row) (a i d : Int) :=
  ∃S : Int → Prop, S i ∧ Copies 13 y a S ∧ Last 13 (fromEdge y a) d ∧
    ∀j, S j → 0<j → j=i

theorem Twins.gap (q : Twins y b i d) (j : Nat) (a : j<(i-13).toNat) :
    y (b+13+↑j)=false := by
  obtain ⟨S,h,w,l,u⟩ := q
  have := l.hi
  rw [show b+13+↑j=b+(13+↑j) by omega]
  cases val : y (b+(13+↑j))
  · rfl
  obtain ⟨k,s,o,v⟩ := w.locate l val
  have := u k s (by omega)
  omega

theorem Twins.copy (q : Twins y b i d) (j : Nat) (a : j<13) :
    y (b+i+↑j)=y (b+↑j) := by
  obtain ⟨_,h,w,_⟩ := q
  rw [w.matchAt _ h _ (by omega) (by omega),Bool.true_and]

theorem fifth_high (e : Edge x b) : run x 7 (b-7+4)=true := by
  obtain ⟨i,j,r⟩ := Back.edge7 e
  have a := word_bit (run x 7) (b-7) (show 4<11 by decide)
  rw [r] at a
  have all : ∀i : Fin 3,∀j : Fin 8, (Back.candidate i j).testBit 4=true := by decide +kernel
  rw [all] at a
  exact a.symm

theorem Repeated.twins (f : Whole x b c) (age : 17≤t)
    (late : c-b+1<2*(t:Int)) (a : Repeated (run x t) (b-↑t)) :
    ∃i d, 13≤i ∧ c+7=b-7+i+d ∧ d+2*(↑t-7)<i ∧ Twins (run x 7) (b-7) i d := by
  obtain ⟨S,⟨i,v,h⟩,m,p,q,z⟩ := (schedule f.first f.finite.steady age).mp a
  have hit : Used m (fromEdge (run x 7) (b-7)) :=
    ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact (f.first.after 7).1⟩
  obtain ⟨d,l⟩ := hit.last
  have le := l.hi
  have pos : 4≤d := by
    obtain ⟨k,s,r,u⟩ := q.locate l (fifth_high f.first)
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
  have bound : c+7=b-7+i+d := by
    obtain ⟨j,s,_,u⟩ := q.locate l (r:=(c+7)-(b-7)) (by
      rw [show b-7+(c+7-(b-7))=c+7 by omega]
      exact (f.after 7).high)
    have := unique j s (by omega)
    omega
  obtain ⟨ws,wl⟩ := q.resize l (z.weaken (m:=13) (by omega)) (by omega)
  exact ⟨i,d,by omega,bound,by omega,S,h,ws,wl,unique⟩

end Rule30.BlankCode
