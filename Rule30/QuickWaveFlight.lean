import Rule30.QuickLaunch

/-!
The front can be read by a second instrument. Until it arrives,
the first eight positive sites avoid both selected NAND payloads.
At the frame just before the last 70 ticks and at the final frame,
a 47-cell prefix of the wave is fixed.
-/
namespace Rule30.Quick.Seven

def Low (x : Row) (t : Nat) := ∀ i : Int, i≤25 → x i=base t i
def Flight (x : Row) (d : Nat) :=
  (∀ i, i<d+20 → Clear (run x i)) ∧
  (∀ i, i+140<d → Low (run x i) i) ∧
  Seen strip0 (run x d) (-15) 0 ∧
  (70≤d → Seen strip0 (run x (d-70)) 0 0)

private theorem move (k : Nat) {x : Row}
    (h : Seen strip0 x (15*(k:Int)-15) 0) : Flight x (70*k) := by
  induction k generalizing x with
  | zero =>
    refine ⟨fun i l => (complete h).2 i (by omega) |>.2.2.1 (by decide) (by omega),
      fun i l => by omega,h,by omega⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := complete h
    have next := a.restart (s:=strip0) (by decide +kernel)
    rw [show 15*(↑(k+1:Nat):Int)-15-15=15*↑k-15 by omega] at next
    obtain ⟨q,r,s,u⟩ := ih next
    rw [show 70*(k+1)=70+70*k by omega]
    refine ⟨?_,?_,by rw [run_add];exact s,?_⟩
    · intro i l
      by_cases p : i<70
      · exact (b i p).2.1 (by omega)
      rw [show i=70+(i-70) by omega,run_add]
      exact q _ (by omega)
    · intro i l
      by_cases p : i<70
      · simpa only [Nat.zero_add,Low] using (b i p).2.2.2 (by omega)
      rw [show i=70+(i-70) by omega,run_add]
      have y := r (i-70) (by omega)
      intro j hj
      rw [y j hj,base,base,show (70+(i-70))%7=(i-70)%7 by omega]
    intro _
    by_cases l : 70≤70*k
    · rw [show 70+70*k-70=70+(70*k-70) by omega,run_add]
      exact u l
    rw [show 70+70*k-70=0 by omega]
    rw [show 15*(↑(k+1:Nat):Int)-15=0 by omega] at h
    exact h

variable {x : Row} {r n z t p a : Nat}

theorem Loaded.flight (l : Loaded x r n z) (u : Launch r z t p a) (e : t+25≤offset r n) :
    Flight x (t+70*(n+p+2)) := by
  obtain ⟨q,f,s,h⟩ := move _ (l.enters u)
  have phase := u.2.1
  refine ⟨?_,?_,by rw [run_add];exact s,?_⟩
  · intro i hi
    by_cases a : i<t
    · intro b m
      apply clear i b
      intro j
      rw [←l.earlier i _ (by omega)]
      exact m j
    rw [show i=t+(i-t) by omega,run_add]
    exact q _ (by omega)
  · intro i hi
    by_cases a : i<t
    · exact fun _ h => l.earlier _ _ (by omega)
    rw [show i=t+(i-t) by omega,run_add]
    intro j hj
    rw [f (i-t) (by omega) j hj,base,base,show (t+(i-t))%7=(i-t)%7 by omega]
  intro _
  rw [show t+70*(n+p+2)-70=t+(70*(n+p+2)-70) by omega,run_add]
  exact h (by omega)

end Rule30.Quick.Seven
