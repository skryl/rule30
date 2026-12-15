import Rule30.ForwardLoomQuartetStrip

/-! Every Flare wave reaches the four test sites in the same way.
The first alarm is simultaneous high on all four sites. -/
namespace Rule30.ForwardLoom.Quartet
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def lit (x : Row) :=
  x (-11)=true ∧ x (-8)=true ∧ x (-7)=true ∧ x (-1)=true

private def waiting (x : Row) :=
  ∃ z : Int,z%13=12 ∧ ∀ i≤-1,x i=bit (z+i)

variable {x : Row} {t n b : Nat}

private theorem dark (w : waiting x) : ¬alarm x := by
  obtain ⟨z,l,w⟩ := w
  have ok : ∀ i : Fin 11, ¬alarm (fun j => bit (12+13*↑i.val+j)) := by unfold alarm;decide +kernel
  let i : Fin 11 := ⟨(z%143).toNat/13,by omega⟩
  have r : z%143=12+13*↑i.val := by dsimp [i];omega
  have e (j : Int) (p : j≤-1) : x j=bit (12+13*↑i.val+j) := (w j p).trans (same (by omega))
  rw [alarm,e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)]
  exact ok i

private theorem far (h : Base x (site n) (47+39*↑t)) : waiting x := by
  refine ⟨47+39*↑t-site n,by unfold site;omega,fun i l => ?_⟩
  rw [h _ (by unfold site;omega)]
  exact same (by omega)

theorem prior (w : Wave x (site n) t) (l : t<flightTime n+4) : ¬alarm x := by
  apply dark
  refine ⟨47+39*↑t-site n,by unfold site;omega,fun i g => ?_⟩
  by_cases a : i<center (site n) t
  · rw [w.1 _ a]
    exact same (by unfold phase center;omega)
  unfold flightTime at l
  unfold center site at a
  have s : i= -1 := by omega
  subst i
  unfold Wave at w
  rw [show center (site n) t= -1 by unfold center site;omega] at w
  have table : ∀ v : Fin 32,∀ j : Fin 2,(flight (20+j.val)).testBit v.val=true →
      v.val.testBit 0=false := by decide +kernel
  have y := table ⟨word x (-1) 5,short ..⟩ ⟨t%26-20,by omega⟩
  dsimp only at y
  rw [show 20+(t%26-20)=t%26 by omega,word_bit _ _ (by decide),Int.natCast_zero,
    Int.add_zero] at y
  rw [y w.2]
  rcases show t=26*n+20 ∨ t=26*n+21 by omega with rfl|rfl
  · rw [same (j:=37+39*20) (by unfold site;omega)];decide
  rw [same (j:=37+39*21) (by unfold site;omega)];decide

theorem hit (w : Wave x (site n) (flightTime n+4)) : lit x := by
  have z : Band x (-2) 36 5 (flight 22) := by
    unfold Wave at w
    rw [show center (site n) (flightTime n+4)= -2 by unfold center site flightTime;omega,
      show (flightTime n+4)%26=22 by unfold flightTime;omega] at w
    exact w.phase (by unfold phase flightTime;omega)
  have table : ∀ i : Fin 32,(flight 22).testBit i.val=true → i.val.testBit 1=true := by
    decide +kernel
  have u := table ⟨word x (-2) 5,short ..⟩ z.2
  rw [word_bit _ _ (by decide)] at u
  rw [lit,z.1 _ (by decide),z.1 _ (by decide),z.1 _ (by decide)]
  exact ⟨by decide,by decide,by decide,u⟩

theorem early (h : Armed x (site n)) (g : ∀ j≤t/11,¬release x (site n) j) :
    ¬alarm (run x t) := by
  have q := ((h.hold g).prefix (t%11) (by omega)).1
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at q
  exact dark (far q)

theorem first (h : Armed x (site n)) (e : Rotor.Front.Pair.Compass.Queue.Flare.first x b) :
    lit (run x (b+4)) ∧ alarm (run x (b+4)) ∧ ∀ t<b+4,¬alarm (run x t) := by
  obtain ⟨k,p,rfl⟩ := (h.exact _).mp e
  have y := (h.start p).run (flightTime n+4)
  rw [Nat.zero_add] at y
  have u := hit y
  rw [←run_add,←Nat.add_assoc] at u
  refine ⟨u,Or.inr (Or.inr (Or.inr ⟨u.1,u.2.1,u.2.2.2⟩)),?_⟩
  intro t l
  by_cases a : t<11*k
  · exact early h (fun j _ => p.2 j (by omega))
  have f := prior ((h.start p).run (t-11*k)) (by omega)
  rwa [←run_add,show 11*k+(t-11*k)=t by omega] at f

end Rule30.ForwardLoom.Quartet
