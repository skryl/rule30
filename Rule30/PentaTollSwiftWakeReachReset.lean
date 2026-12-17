import Rule30.PentaTollSwiftWakeReachAll

/-!
What one moving column reveals. Its longest possible zero run
starts exactly when the whole prefix through that column has
returned to zeros with phase zero. On the one-marker seed these
runs recur for every register width. The gap length is a theorem
about the signal and is not used to drive the evolution.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
set_option Elab.async false
set_option maxHeartbeats 1800000

def Quiet (x : Row) (b : Int) (t n : Nat) :=
  ∀ u,u<gap n → Ruler.frame x (t+u) (b-↑n)=false

def Reset (x : Row) (t n : Nat) :=
  ∀ i≥ -↑n,Ruler.frame x t i=row [] i

variable {x : Row} {t n : Nat} {b : Int}

theorem Quiet.interval (q : Quiet x b t n) (i : Int) (l : b-↑n≤i) (r : i≤b+1) :
    Ruler.frame x t i=false := by
  by_cases e : b-↑n=i
  · rw [←e];exact q 0 (by unfold gap;omega)
  have z (u : Nat) (a : t≤u) (p : u<t+gap n) : Ruler.frame x u (b-↑n)=false := by
    have g := q (u-t) (by omega)
    rwa [Nat.add_sub_of_le a] at g
  exact zeros x _ _ (gap n-1)
    (fun u a p => (z (u+1) (by omega) (by omega)).trans (z u a (by omega)).symm)
    _ (by omega) (by unfold gap;omega)

theorem zeroPrefix (i : Int) (l : i≤2) : row [] i=false := by
  by_cases u : i=2
  · rw [u];exact (mark []).2.1
  exact markerOnly 0 i (by omega)

theorem Quiet.reset (q : Quiet x 0 t n) (h : Mark x) : Reset x t n := by
  have g := q.interval 1 (by omega) (by omega)
  have v := clock h t
  rw [phase,Int.add_comm] at v
  rw [Ruler.frame,v,decide_eq_false_iff_not] at g
  have p : Mark (Ruler.frame x t) := by
    rw [show t=2*(t/2) by omega]
    exact h.shift _
  intro i l
  by_cases r : 0<i
  · exact strict p (mark []) _ r
  rw [q.interval i (by omega) (by omega),zeroPrefix _ (by omega)]

theorem Reset.quiet (e : Reset x t n) : Quiet x 0 t n := by
  intro u l
  rw [Int.zero_sub,Ruler.add,Ruler.same e _ _ (by omega)]
  exact Reach.quiet 2 zeroPrefix _ _ (by unfold gap at l;omega)

theorem reset (h : Mark x) (n t : Nat) :
    Quiet x 0 t n ↔ Reset x t n := ⟨fun q => q.reset h,Reset.quiet⟩

theorem Quiet.next (q : Quiet x 0 t n) (h : Mark x) :
    Ruler.frame x (t+gap n) (-↑n)=true := by
  obtain ⟨u,b,f⟩ := forced x t (show 0≤n+3 by omega) (marker h t)
  rw [show (3:Int)+↑(0:Nat)-↑(n+3:Nat)= -↑n by omega] at f
  rcases Nat.lt_or_eq_of_le (show u≤gap n by unfold gap;unfold span at b;omega) with a|a
  · have z := q u a
    rw [Int.zero_sub,f] at z
    contradiction
  rwa [←a]

theorem recurring (n m : Nat) : Quiet (row []) 0 (length (n+1)*m) n := by
  apply Reset.quiet
  intro i l
  have g := (restore (mark []) (n+1)).repeatAt m 0 i (by omega)
  rwa [Nat.add_zero,Ruler.origin] at g

theorem value (x : Row) (b : Int) (t u n : Nat) :
    Ruler.frame x (t+u) (b-↑n)=run x (t+u) (b+↑(t+u:Nat)-↑n) := by
  rw [Ruler.frame,show b-↑n+↑(t+u:Nat)=b+↑(t+u:Nat)-↑n by omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
