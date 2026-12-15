import Rule30.CompassQueueFlarePortVeto

/-! The tenth tick supplies a physical NOR. With the lower eight
sites in position, all four possible values of the adjacent input
pair are legal, with arbitrary continuation above the pins. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Center (word_bit)
open Center.Reverse (word short crop)

def Pin (x : Row) (a : Int) := Base x (a+8) (55+39*10)
def pairLow (x : Row) (a : Int) := x (a+8)=false ∧ x (a+9)=false

variable {x y : Row} {a : Int} {n j : Nat}

theorem Pin.fresh (h : Pin x a) (e : ∀ i<a+8,y i=x i) : Pin y a := by
  intro i hi
  rw [e _ hi,h _ hi]

theorem Pin.ready (h : Pin x a) : Ready (Rule30.step x) a := by
  have g := Base.next h (d:=false) (.inr (.inl (by decide)))
  rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero] at g
  exact readyOfBase (g.phase (by decide))

theorem Pin.value (h : Pin x a) : Rule30.step x (a+8)=true ↔ pairLow x a := by
  rw [Rule30.step,h _ (by omega),show 55+39*10+(a+8-1-(a+8))=444 by omega,
    show a+8+1=a+9 by omega,pairLow]
  cases x (a+8) <;> cases x (a+9) <;> decide

theorem Pin.contact (h : Pin x a) : request (Rule30.step x) a 0 ↔ pairLow x a := by
  have f : Rule30.step x (a+7)=false := by
    rw [←show (word (Rule30.step x) a 8).testBit 7=Rule30.step x (a+7) from
      word_bit _ _ (by decide),h.ready.2]
    decide
  change (Rule30.step x (a+7)=false ∧ Rule30.step x (a+8)=true) ↔ _
  rw [f,h.value]
  simp

theorem Pin.rest (h : Pin x a) (e : ¬pairLow x a) : Rest (Rule30.step x) a := by
  have f : word (Rule30.step x) a 9%256=120 := (crop _ _ 8).trans h.ready.2
  rcases h.ready.good with w|w
  · have z := w.words
    exact ⟨h.ready.1,by omega⟩
  exact False.elim (e (h.contact.mp w.pair))

theorem Pin.first (h : Pin x (site n)) (e : pairLow x (site n)) :
    Flare.first x (30+26*n) := by
  rw [show 30+26*n=1+(11*0+11+flightTime n) by unfold flightTime;omega]
  apply Flare.first.shift
  · exact (time h.ready _).mpr ⟨0,⟨h.contact.mpr e,fun _ hi => False.elim (by omega)⟩,rfl⟩
  intro i hi
  rw [show i=0 by omega,run]
  exact Base.quiet h (by unfold site;omega) (by unfold site;omega)

theorem Pin.deferred (h : Pin x (site n)) (e : ¬pairLow x (site n)) (t : Nat)
    (v : Flare.first x t) : 41+26*n≤t := by
  have z : 0<t := by
    cases t with
    | zero => exact False.elim (Base.quiet h (by unfold site;omega) (by unfold site;omega) v.1)
    | succ t => omega
  have b : Flare.first (run x 1) (t-1) := by
    refine ⟨?_,?_⟩
    · rw [←run_add, Nat.add_sub_of_le z]
      exact v.1
    intro i hi
    rw [←run_add]
    exact v.2 _ (by omega)
  obtain ⟨j,_,w⟩ := ((h.rest e).time _).mp b
  omega

theorem Pin.response (h : Pin x (site n)) :
    Flare.first x (30+26*n) ↔ pairLow x (site n) := by
  refine ⟨fun v => ?_,h.first⟩
  apply Classical.byContradiction
  intro f
  have z := h.deferred f _ v
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem stable : ∀ i : Fin 2048,(hold 10).testBit i.val=true →
    i.val.testBit 0=false ∧ i.val.testBit 1=true := by decide +kernel

theorem Waiting.frame (h : Waiting x a) :
    Base (run x 10) (a+7) (54+39*10) := by
  have w := h.mid 10 (by decide)
  have z := stable ⟨word (run x 10) (a+5) 11,short ..⟩ w.2
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
  intro i hi
  by_cases g : i<a+5
  · rw [w.1 _ g]
    congr 1
    omega
  by_cases k : i=a+5+↑(0:Nat)
  · rw [k,z.1,show 54+39*10+(a+5+↑(0:Nat)-(a+7))=442 by omega]
    decide
  rw [show i=a+5+↑(1:Nat) by omega,z.2,
    show 54+39*10+(a+5+↑(1:Nat)-(a+7))=443 by omega]
  decide

theorem Waiting.pin (h : Waiting x a)
    (z : run x 11 (a+7)=false) (g : run x 11 (a+8)=false) :
    Pin (run x 10) a := by
  have u := h.frame
  have f : run x 10 (a+7)=true := by
    rw [run,Rule30.step,u _ (by omega),show 54+39*10+(a+7-1-(a+7))=443 by omega,
      show a+7+1=a+8 by omega] at z
    rw [run,Rule30.step,show a+8-1=a+7 by omega] at g
    cases b : run x 10 (a+7)
    · rw [b] at z g
      cases c : run x 10 (a+8) <;> rw [c] at z g
      · contradiction
      simp [localRule] at g
    rfl
  intro i hi
  by_cases b : i<a+7
  · rw [u _ b]
    congr 1
    omega
  rw [show i=a+7 by omega,f,show 55+39*10+(a+7-(a+8))=444 by omega]
  decide

theorem recurring (h : Rest x a) (e : ∀ i≤j+1,¬request x a i)
    (f : j≠0 ∨ ¬Veto x a) :
    Pin (run x (11*j+10)) a ∧ ¬pairLow (run x (11*j+10)) a := by
  have g : ∀ i≤j,¬request x a i := fun i hi => e i (by omega)
  have z : run x (11*(j+1)) (a+7)=false := by
    rw [←Bool.not_eq_true,once h g]
    rintro ⟨v,w⟩
    exact f.elim (fun u => u v) (fun u => u w)
  have b : run x (11*(j+1)) (a+8)=false := by
    rw [←Bool.not_eq_true,←single h g f]
    exact e _ (by omega)
  rw [Nat.mul_succ,run_add] at z b
  have p := (resting h g).pin z b
  rw [run_add]
  refine ⟨p,fun v => ?_⟩
  have k := p.value.mpr v
  change run (run x (11*j)) 11 (a+8)=true at k
  rw [b] at k
  contradiction

theorem replace (h : Rest x (site n)) (e : ∀ i≤j+1,¬request x (site n) i)
    (f : j≠0 ∨ ¬Veto x (site n))
    (k : ∀ i<site n+8,y i=run x (11*j+10) i) :
    (first y (30+26*n) ↔ pairLow y (site n)) ∧
    (¬pairLow y (site n) → Rest (Rule30.step y) (site n) ∧
      ∀ u,first y u → 41+26*n≤u) := by
  have p := (recurring h e f).1.fresh k
  exact ⟨p.response,fun b => ⟨p.rest b,p.deferred b⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
