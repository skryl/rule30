import Rule30.LampStopQuintWakeBeat

/-!
One orbit brings all four phases to a fixed listening site.
After crossing m sixty-site periods the phase has advanced by 2m,
so the high bit has incorporated the parity of the distance.
The low bit and the separate data bit remain available.
-/
namespace Rule30.LampStop.Quint.Wake
open Grid.Revisit.ClockRail
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

def stock (j : Int) : Row := fun z => tile.testBit ((z-j)%60).toNat

def place (j : Int) (b : Bool) (i : Index) (y : Row) : Row := fun z =>
  if z<j then stock j z else
  if (z-j).toNat<size b i then (word b i).testBit (z-j).toNat else y z

theorem placed (j : Int) (b : Bool) (i : Index) (y : Row) :
    Live (place j b i y) j b i := by
  constructor
  · intro k u l
    unfold place stock
    rw [if_pos (by omega)]
    congr 1; omega
  intro k l
  unfold place
  rw [if_neg (by omega),show (j+↑k-j).toNat=k by omega,if_pos l]

variable {x : Row} {m t : Nat} {b c : Bool} {i : Index}

theorem Pair.quiet (h : Pair x (60*m) b c) (l : t<180*m+6) :
    run x t 0=Beat.normal t := by
  induction m generalizing x t with
  | zero =>
    rw [show (60:Int)*↑(0:Nat)=0 by rfl] at h
    exact h.now.1 _ (by omega)
  | succ m ih =>
    by_cases u : t<180
    · simpa using h.early m u
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 180≤t by omega)
    have y := h.visit 2
    rw [show 90*2=180 by rfl,
      show (60:Int)*↑(m+1:Nat)-30*↑(2:Nat)=60*↑m by omega,
      show (c ^^ (2%2==1))=c by cases c <;> rfl] at y
    rw [run_add,ih y (by omega),Beat.normal,Beat.normal,show (180+r)%12=r%12 by omega]

theorem Pair.arrival (h : Pair x (60*m) b c) :
    Pair (run x (180*m)) 0 b c := by
  have g := h.visit (2*m)
  rw [show 90*(2*m)=180*m by omega,show (60:Int)*↑m-30*↑(2*m:Nat)=0 by omega,
    show 2*m%2=0 by omega,show (c ^^ (0==1))=c by cases c <;> rfl] at g
  exact g

theorem Pair.first (h : Pair x (60*m) b c) :
    Beat.sees x (180*m+4) ∧ (∀t<180*m+4,¬Beat.sees x t) ∧ run x (180*m+4) 4=b := by
  have e := h.arrival.now
  refine ⟨?_,?_,?_⟩
  · simp only [Beat.sees,Beat.hit]
    rw [h.quiet (by omega),h.quiet (by omega),show 180*m+4+2=180*m+6 by omega,run_add,e.2.1,
      Beat.normal,Beat.normal,show (180*m+4)%12=4 by omega,show (180*m+4+1)%12=5 by omega]
    decide
  · intro t l
    simp only [Beat.sees,Beat.hit]
    rw [h.quiet (by omega),h.quiet (by omega),h.quiet (by omega)]
    exact Beat.silent t
  rw [run_add];exact e.2.2

theorem Live.arrival (h : Live x (60*m) b i) :
    Live (run x (180*m)) 0 b (stage i (2*m)) := by
  have g := h.visit (2*m)
  rw [show 90*(2*m)=180*m by omega,show (60:Int)*↑m-30*↑(2*m:Nat)=0 by omega] at g
  exact g

theorem phase (i : Index) (m : Nat) :
    lo (stage i (2*m))=lo i ∧ hi (stage i (2*m))=(hi i ^^ (m%2==1)) := by
  have e : ∀u, ∀r : Fin 2,
      lo (stage u (2*r.val))=lo u ∧ hi (stage u (2*r.val))=(hi u ^^ (r.val%2==1)) := by
    decide +kernel
  have v := e i ⟨m%2,by omega⟩
  dsimp only at v
  rw [show stage i (2*(m%2))=stage i (2*m) by
        apply Fin.ext;change (i.val+2*(m%2))%4=(i.val+2*m)%4;omega,
      Nat.mod_mod] at v
  exact v

theorem Live.register (h : Live x (60*m) b i) :
    run x (180*m) 7=b ∧ run x (180*m) 75=lo i ∧
    run x (180*m) 314=(hi i ^^ (m%2==1)) := by
  obtain ⟨a,d,r,_⟩ := h.arrival.taps
  exact ⟨a,d.trans (phase i m).1,r.trans (phase i m).2⟩

end Rule30.LampStop.Quint.Wake
