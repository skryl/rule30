import Rule30.ForwardLoomEchoGap

/-! A four-site simultaneous test on armed Flare orbits. All inputs
are raw cells at the current time. The first positive test is exactly
the first missed high of the site-2 signal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (breaks first_miss)
set_option Elab.async false

def reject (a b c d : Bool) : Bool :=
  if d then xor (xor a b) c else a || !c

def alarm (x : Row) := reject (x (-5)) (x (-4)) (x (-2)) (x 2)

def begins (x : Row) (b : Nat) :=
  alarm (run x b)=true ∧ ∀t<b,alarm (run x t)=false

private def carrier (n t : Nat) : Row := fun j => bit (47+39*↑t+(j-site n))

private theorem routine (n t : Nat) : alarm (carrier n t)=false := by
  have eq : carrier n t=carrier 0 ((t+7*n)%11) := by
    funext i
    exact same (by unfold site; omega)
  have f : ∀q : Fin 11, alarm (carrier 0 q.val)=false := by decide +kernel
  rw [eq]
  exact f ⟨_,by omega⟩

variable {x : Row} {n b t : Nat}

theorem quiet (h : Armed x (site n)) (g : ¬rings x) (t : Nat) :
    alarm (run x t)=false := by
  have q := ForwardLoom.Echo.idle h g
  rw [alarm,q (-5) (by unfold site; omega),q (-4) (by unfold site; omega),
      q (-2) (by unfold site; omega),q 2 (by unfold site; omega)]
  exact routine n t

private theorem west (h : Armed x (site n)) (e : first x (b+1)) (l : t≤b)
    {j : Int} (a : j≤0) : run x t j=carrier n t j := by
  obtain ⟨k,g,d⟩ := (h.exact _).mp e
  by_cases r : 11*k≤t
  · have v := ((h.start g).run (t-11*k)).1 j
      (by unfold center site; unfold flightTime at d; omega)
    rw [←run_add,Nat.add_sub_of_le r] at v
    rw [v]
    exact same (by unfold phase center; omega)
  have q := ((h.hold (k:=t/11) (fun i y => g.2 i (by omega))).prefix (t%11)
    (by omega)).1 j (by unfold site; omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at q
  rw [q]
  exact same (by omega)

theorem start (h : Armed x (site n)) (e : first x (b+1)) : begins x b := by
  obtain ⟨_,q,_,v⟩ := Column.Heartbeat.clock h e
  constructor
  · rw [alarm,west h e (Nat.le_refl _) (by decide),west h e (Nat.le_refl _) (by decide),
      west h e (Nat.le_refl _) (by decide),v]
    obtain ⟨k,_,d⟩ := (h.exact _).mp e
    have eq : carrier n b=carrier 0 6 := by
      funext i
      exact same (by unfold site; unfold flightTime at d; omega)
    rw [eq]
    decide +kernel
  intro t a
  have g : run x t 2=carrier n t 2 := by
    rw [q t a]
    exact same (by unfold Column.offset; omega)
  rw [alarm,west h e (Nat.le_of_lt a) (by decide),west h e (Nat.le_of_lt a) (by decide),
      west h e (Nat.le_of_lt a) (by decide),g]
  exact routine n t

theorem exact (h : Armed x (site n)) : begins x b ↔ breaks x b := by
  rw [first_miss h]
  refine ⟨fun e => ?_,start h⟩
  have r : rings x := Classical.byContradiction (fun g =>
    Bool.false_ne_true ((quiet h g b).symm.trans e.1))
  obtain ⟨k,q⟩ := earliest (h.detector.mp r)
  have f := h.report q
  obtain ⟨u,d⟩ : ∃u,11*k+flightTime n=u+1 :=
    ⟨11*k+flightTime n-1,by unfold flightTime; omega⟩
  rw [d] at f
  have a := start h f
  rcases Nat.lt_trichotomy u b with l|l|l
  · exact False.elim (Bool.false_ne_true ((e.2 u l).symm.trans a.1))
  · rwa [←l]
  exact False.elim (Bool.false_ne_true ((a.2 b l).symm.trans e.1))

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash
