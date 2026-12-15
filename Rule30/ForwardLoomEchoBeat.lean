import Rule30.ForwardLoomEchoGap

/-! The two-site observer has exactly the same first break as
the original site 2. It can resume listening at any later tick. -/
namespace Rule30.ForwardLoom.Echo
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (breaks first_miss incompatible missing)
open Center (word_bit)
open Center.Reverse (word short)

variable {x : Row} {n t b : Nat}

private theorem near (w : Wave x (site n) t) (l : t+1<flightTime n) :
    x 1=bit (47+39*↑t+(1-site n)) := by
  by_cases a : 1<center (site n) t
  · rw [w.1 _ a]
    exact same (by unfold phase center;omega)
  unfold Wave at w
  unfold flightTime at l
  unfold center site at a
  rw [show center (site n) t=1 by unfold center site;omega,
    show t%26=16 by omega] at w
  have table : ∀ i : Fin 32, (flight 16).testBit i.val=true →
      i.val.testBit 0=false := by decide +kernel
  have u := table ⟨word x 1 5,short ..⟩ w.2
  rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at u
  have v : t=26*n+16 := by omega
  rw [u,same (j:=91) (by unfold site;omega)]
  decide

theorem one (h : Armed x (site n)) (e : first x (b+1)) (a : t<b) :
    run x t 1=bit (47+39*↑t+(1-site n)) := by
  obtain ⟨k,p,v⟩ := (h.exact _).mp e
  by_cases l : 11*k≤t
  · have u := near ((h.start p).run (t-11*k)) (by omega)
    rw [←run_add,show 11*k+(t-11*k)=t by omega] at u
    rw [u]
    exact same (by omega)
  have g : ∀ j≤t/11,¬release x (site n) j := fun j _ => p.2 _ (by omega)
  have z := ((h.hold g).prefix (t%11) (by omega)).1 1 (by unfold site;omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at z
  rw [z]
  exact same (by omega)

def firstChange (x : Row) (b : Nat) :=
  11≤b ∧ reading x 1 (b-11)≠reading x 1 b ∧
  ∀t,11≤t → t<b → reading x 1 (t-11)=reading x 1 t

theorem beat (h : Armed x (site n)) (e : breaks x b) : firstChange x b := by
  have w := (first_miss h).mp e
  refine ⟨e.1.1,fun q => incompatible e.1 (congrArg Prod.snd q.symm),?_⟩
  intro u a c
  refine Prod.ext ?_ (e.2 u a c).symm
  change run x (u-11) 1=run x u 1
  rw [one h w (by omega),one h w c]
  exact same (by omega)

theorem synchronous (h : Armed x (site n)) : firstChange x b ↔ breaks x b := by
  refine ⟨fun g => ?_,beat h⟩
  have r : rings x := by
    apply Classical.byContradiction
    intro f
    apply g.2.1
    rw [show b=b-11+11 from (Nat.sub_add_cancel g.1).symm]
    rw [Nat.add_sub_cancel]
    exact Prod.ext (periodic h f 1 (by unfold site;omega) _).symm
      (periodic h f 2 (by unfold site;omega) _).symm
  obtain ⟨k,p⟩ := earliest (h.detector.mp r)
  have w := h.report p
  rw [show 11*k+flightTime n=11*k+flightTime n-1+1 by unfold flightTime;omega] at w
  have y := missing h w
  have z := beat h y
  rcases Nat.lt_trichotomy b (11*k+flightTime n-1) with l|l|l
  · exact False.elim (g.2.1 (z.2.2 b g.1 l))
  · rwa [l]
  exact False.elim (z.2.1 (g.2.2 _ z.1 l))

end Rule30.ForwardLoom.Echo
