import Rule30.ForwardLoomContact

/-!
Move the readout thirteen sites up the same Flare line. A nine-cell
word there can distinguish even a simultaneous pulse and closure.
The whole upper continuation remains unrestricted.
-/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word crop)

def east (x : Row) : Row := fun i => x (i+13)

/-- Read 000010011 at absolute sites 6 through 14. -/
def probe : Detector where
  start := 6
  pattern := [false,false,false,false,true,false,false,true,true]
  nonempty := by decide

def At (x : Row) (t : Nat) :=
  probe.fires (run x t) ∧ ∀ s<t, ¬probe.fires (run x s)

variable {x : Row} {n d t : Nat}

theorem list (x : Row) : probe.fires x ↔ word x 6 9=400 := by
  have k : ∀ i : Fin 9, probe.pattern.get i=(400:Nat).testBit i.val := by decide
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<9
    · rw [word_bit _ _ hi]
      exact (h ⟨i,hi⟩).trans (k ⟨i,hi⟩)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short x 6 9) big),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 400<2^9) big)]
  intro h i
  have a : i.val<9 := i.isLt
  rw [k,←h,word_bit _ _ a]
  rfl

theorem runEast (x : Row) (t : Nat) : run (east x) t=east (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    rw [step,east,east,east,east,step,show i-1+13=i+13-1 by omega,show i+1+13=i+13+1 by omega]

theorem raise (h : Armed x (site (n+1))) : Armed (east x) (site n) := by
  have loc : site (n+1)=site n+13 := by dsimp [site];omega
  constructor
  · intro i hi
    rw [east,h.1 _ (by omega),loc,show i+13-(site n+13)=i-site n by omega]
  rw [←h.2,loc]
  simp only [word,east]
  rw [show site n+1+13=site n+13+1 by omega,
    show site n+1+1+13=site n+13+1+1 by omega,
    show site n+1+1+1+13=site n+13+1+1+1 by omega]

theorem pair (x : Row) (n j : Nat) :
    low (east x) (site n) j ↔ low x (site (n+1)) j := by
  rw [low,low,runEast,runEast,east,east,show site n+3+13=site (n+1)+3 by dsimp [site];omega]

theorem implies (f : probe.fires x) : lit (east x) := by
  exact ⟨f ⟨5,by decide⟩,f ⟨6,by decide⟩,f ⟨7,by decide⟩,f ⟨8,by decide⟩⟩

/-- The leading change in 0011 is at site one. The untouched prefix
includes site zero even on the arrival tick. -/
theorem tracked (h : Armed x (site n)) (t : Nat)
    (g : ∀ j<t, ¬lit (run x j)) (i : Int) (hi : i≤0) :
    run x t i=bit (38-13*↑n+39*↑t+i) := by
  by_cases v : ∀ j≤t/11, ¬release x (site n) j
  · have b := ((h.hold v).prefix (t%11) (by omega)).1
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at b
    rw [b _ (by dsimp [site];omega)]
    apply same
    dsimp [site]
    omega
  have z : ∃ j, j≤t/11 ∧ release x (site n) j := by
    apply Classical.byContradiction
    intro no
    exact v (fun j a r => no ⟨j,a,r⟩)
  obtain ⟨j,b,r⟩ := z
  obtain ⟨p,f⟩ := earliest ⟨j,r⟩
  have bound : p≤j := Nat.le_of_not_lt (fun a => f.2 _ a r)
  have rem : t≤11*p+flightTime n := Nat.le_of_not_lt (fun a => g _ a (h.report f).1)
  by_cases last : t=11*p+flightTime n ∧ i=0
  · rw [last.2,last.1,(h.report f).1.2.2.1,same (j:=25) (by dsimp [flightTime];omega)]
    decide
  have y := ((h.start f).run (t-11*p)).1
  rw [←run_add,show 11*p+(t-11*p)=t by omega] at y
  rw [y _ (by dsimp [center,site];dsimp [flightTime] at rem last;omega)]
  apply same
  dsimp [site,phase,center]
  omega

theorem field (h : Armed (east x) (site n)) (a : aligned (n+1) d) (ht : t≤d)
    (g : ∀ j<t, ¬lit (run (east x) j)) : Clear (run x t) (d-t) := by
  intro i hi
  have y := tracked h _ g (i-13) (by omega)
  rw [runEast,east,show i-13+13=i by omega] at y
  rw [y,plain]
  apply same
  unfold aligned at a
  omega

theorem arrival (h : Armed (east x) (site n)) (g : first (east x) t) :
    probe.fires (run x t) := by
  obtain ⟨k,_,e⟩ := (h.exact _).mp g
  intro j
  have h9 : j.val<9 := j.isLt
  by_cases endBit : j.val=8
  · have q := g.1.2.2.2
    rw [runEast,east] at q
    rw [show j=⟨8,by decide⟩ from Fin.ext endBit]
    exact q
  have u := tracked h _ g.2 (↑j.val-7) (by omega)
  rw [runEast,east,show (↑j.val:Int)-7+13=probe.start+↑j.val by
    change _=(6:Int)+_;omega] at u
  rw [u,same (j:=18+↑j.val) (by dsimp [flightTime] at e;omega)]
  have y : ∀ i : Fin 9, i.val<8 → bit (18+↑i.val)=probe.pattern.get i := by decide
  exact y j (by omega)

theorem precedence (h : Armed (east x) (site n)) (a : aligned (n+1) d)
    (g : first (east x) t) (early : t<d) : At (join x d) t := by
  obtain ⟨k,_,e⟩ := (h.exact _).mp g
  have sep : t+11≤d := by
    unfold aligned at a
    dsimp [flightTime] at e
    omega
  have eq (s : Nat) (b : s≤t) :
      probe.fires (run (join x d) s) ↔ probe.fires (run x s) := by
    have m (i : Fin probe.pattern.length) :
        run (join x d) s (probe.start+↑i.val)=run x s (probe.start+↑i.val) :=
      above _ _ _ _ (by change ray d+↑s<(6:Int)+_;dsimp [ray];omega)
    simp only [Detector.fires,m]
  refine ⟨(eq t (by omega)).mpr (arrival h g),?_⟩
  intro j hj y
  apply g.2 j hj
  rw [runEast]
  exact implies ((eq j (by omega)).mp y)

end Rule30.ForwardLoom.Valve
