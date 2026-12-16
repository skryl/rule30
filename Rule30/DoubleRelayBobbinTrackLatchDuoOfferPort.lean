import Rule30.CompassQueueFlarePortPin

/-! When no earlier signal has started, the entire half-line below
site 17 is restored. A single raw bit at 17 decides the next flight.
The eastern continuation at contact can be replaced arbitrarily. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

def Free (x : Row) := ∀j<17,x j=bit (38+j)
def Prepared (x : Row) := ∀j<20,x j=bit (38+j)
def Clear (x : Row) (k : Nat) := ∀u<11*k+29,¬first x u
def read (x : Row) (k : Nat) := run x (11*k) 17

variable {x y : Row} {k n : Nat}

theorem Prepared.opened (p : Prepared x) : Port.Rest x (site 0) := by
  rw [show site 0=9 by decide]
  refine ⟨fun i l => ?_,?_⟩
  · rw [p _ (by omega),show 47+(i-9)=38+i by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<9
  · have h : ∀v : Fin 9,bit (38+(9+↑v.val))=(120:Nat).testBit v.val := by decide +kernel
    rw [word_bit _ _ l,p _ (by omega)]
    exact h ⟨i,l⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt l))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 120<2^9 by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt l)))]

theorem Prepared.normal (p : Prepared x) : ¬Port.Veto x (site 0) :=
  Port.normal ((p _ (by decide : site 0+10<20)).trans (by decide))

theorem Prepared.previous (p : Prepared x) (h : Clear x k) :
    ∀j<k,¬Port.request x (site 0) j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro e a
    have f : Port.firstRequest x (site 0) j := ⟨a,fun i l=>ih i l (by omega)⟩
    exact h _ (by unfold flightTime;omega)
      ((Port.time p.opened.ready _).mpr ⟨j,f,rfl⟩)

theorem Prepared.west (p : Prepared x) (h : Clear x k) : Free (run x (11*k)) := by
  have g := p.previous h
  have s := Port.before p.opened.ready g
  have d : run x (11*k) (site 0+7)=false := by
    cases k with
    | zero => exact (p _ (by decide : site 0+7<20)).trans (by decide)
    | succ k =>
      rw [←Bool.not_eq_true,Port.once p.opened (fun j l => g j (by omega))]
      exact fun q=>p.normal q.2
  have w : wrd (run x (11*k)) (site 0) 8=120 := by
    rw [←Port.shrink _ _ 9 8 (by decide)]
    rcases s with r|r
    · rcases r.words with b|b
      · rw [b]
      have a := word_bit (run x (11*k)) (site 0) (show 7<9 by decide)
      rw [b,show (↑(7:Nat):Int)=7 by decide,d] at a
      exact False.elim (Bool.false_ne_true a.symm)
    rw [r.2]
  have f := s.armed.1
  rw [show site 0=9 by decide] at w f
  intro j l
  by_cases b : j<9
  · rw [f _ b,show 47+(j-9)=38+j by omega]
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=9+↑i := ⟨(j-9).toNat,by omega⟩
  have a : ∀v : Fin 8,(120:Nat).testBit v.val=bit (38+(9+↑v.val)) := by decide +kernel
  rw [←word_bit (run x (11*k)) 9 (show i<8 by omega),w]
  exact a ⟨_,by omega⟩

theorem Prepared.sensed (p : Prepared x) (h : Clear x k) :
    read x k=true ↔ first x (11*k+29) := by
  have a : run x (11*k) (site 0+7)=false :=
    (p.west h _ (by decide : site 0+7<17)).trans (by decide)
  rw [Port.time p.opened.ready]
  constructor
  · exact fun f => ⟨k,⟨⟨a,f⟩,p.previous h⟩,by unfold flightTime;omega⟩
  rintro ⟨j,b,e⟩
  rw [show k=j by unfold flightTime at e;omega]
  exact b.1.2

theorem Free.ready (f : Free y) : Port.Ready y (site 0) := by
  apply Port.readyOfBase
  intro j l
  rw [show site 0=9 by decide] at l ⊢
  rw [f _ (by omega),show 55+(j-(9+8))=38+j by omega]

theorem Free.decides (f : Free y) :
    (first y 29 ↔ y 17=true) ∧ (y 17=false → ∀u, first y u → 40≤u) := by
  have h : Port.request y (site 0) 0 ↔ y 17=true := by
    change (y 16=false ∧ y 17=true) ↔ _
    rw [f _ (by decide),show bit (38+16)=false by decide]
    simp
  constructor
  · rw [Port.time f.ready]
    constructor
    · rintro ⟨j,g,e⟩
      rw [show j=0 by unfold flightTime at e;omega] at g
      exact h.mp g.1
    exact fun b => ⟨0,⟨h.mpr b,fun _ g=>False.elim (by omega)⟩,rfl⟩
  intro b u e
  obtain ⟨j,v,a⟩ := (Port.time f.ready _).mp e
  have k : j≠0 := by
    rintro rfl
    exact Bool.false_ne_true (b.symm.trans (h.mp v.1))
  unfold flightTime at a
  omega

def change (x : Row) (k : Nat) (b : Bool) : Row :=
  fun j=>if j=17 then b else run x (11*k) j

theorem Prepared.control (p : Prepared x) (h : Clear x k) (b : Bool) :
    (first (change x k b) 29 ↔ b=true) ∧
      (b=false → ∀u,first (change x k b) u → 40≤u) := by
  have f : Free (change x k b) := by
    intro j l
    rw [change,if_neg (by omega),p.west h j l]
  simpa only [show change x k b 17=b from rfl] using f.decides

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
