import Rule30.DoubleRelayBobbinTrackFlareEchoDiodeWave

/-! Date the first alarm from the one-bit OR stream without supplying
the launch time or a clock phase to the detector. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
set_option Elab.async false

def offset (n : Nat) := 8+7*n
def early (x : Row) (u : Nat) := report x u ∧ ∀v<u,¬report x v

variable {x : Row} {n j t u k : Nat}

private theorem stock (h : Base x (site n) (47+39*↑j)) (z : j%11=t%11) :
    sensor x=note (offset n+t) := by
  rw [sensor,h _ (by unfold site;omega),h _ (by unfold site;omega),clock]
  congr 1 <;> exact same (by unfold offset site;omega)

private theorem waiting (h : Armed x (site n)) (a : ∀i≤t/11,¬release x (site n) i) :
    sensor (run x t)=note (offset n+t) := by
  have b := ((h.hold a).prefix (t%11) (by omega)).1
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at b
  exact stock b (by omega)

private theorem goodAt (a : ∀i≤t,sensor (run x i)=note (offset n+i)) : ¬report x t := by
  rintro ⟨b,c⟩
  apply c
  refine ⟨offset n+(t-5),fun i l => ?_⟩
  rw [←run_add,a _ (by omega),Nat.add_assoc]

theorem silent (h : Armed x (site n)) (a : ¬rings x) (t : Nat) : ¬report x t :=
  goodAt (n:=n) fun _ _ => waiting h (fun i _ b => a (h.detector.mpr ⟨i,b⟩))

private theorem near (a : Wave x (site n) j) (l : j<flightTime n+12)
    (z : j%11=t%11) : sensor x=note (offset n+t) := by
  have g := a.1
  have r := a.2
  by_cases b : -5<center (site n) j
  · rw [sensor,g _ (by omega),g _ b,clock]
    congr 1 <;> exact same (by unfold phase center site offset;omega)
  have v : center (site n) j= -5 := by
    unfold center site at *;unfold flightTime at l;omega
  have p : j%26=2 ∨ j%26=3 := by unfold center site at v;omega
  have e : x (-6)=bit (phase j-1) := by
    rw [g _ (by omega),v];congr 1
  rw [v] at r
  rw [sensor,e,clock,same (i:=6+39*↑(offset n+t)) (j:=phase j-1)
      (by unfold phase offset;unfold center site at v;omega),
    same (i:=7+39*↑(offset n+t)) (j:=phase j)
      (by unfold phase offset;unfold center site at v;omega),
    same (i:=phase j-1) (j:=phase (j%26)-1) (by have := modulo j;omega),
    same (modulo j)]
  rcases p with s|s
  · rw [s]
    have y : bit (phase 2-1)=true := by decide
    rw [y,Bool.true_or,Bool.true_or]
  have y : ∀i : Fin 32,(flight 3).testBit i.val=true → i.val.testBit 0=bit (phase 3) :=
    by decide +kernel
  rw [s] at r ⊢
  have m := y ⟨word x (-5) 5,short ..⟩ r
  rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at m
  rw [m]

theorem before (h : Armed x (site n)) (f : first x t) (l : u<t+12) :
    sensor (run x u)=note (offset n+u) := by
  obtain ⟨k,e,rfl⟩ := (h.exact _).mp f
  by_cases b : u<11*k
  · exact waiting h (fun i r => e.2 i (by omega))
  have g := (h.start e).run (u-11*k)
  rw [Nat.zero_add,←run_add,Nat.add_sub_of_le (by omega)] at g
  exact near g (by omega) (by omega)

/-- Carry the five-bit prefix from phase 25 across the table seam
without widening back to the much larger phase-zero initial set. -/
private def flightEnd : Nat → Nat
  | 0 => 0x88808880
  | 1 => 0x10001
  | 2 => 0x1010001
  | 3 => 0x2020002
  | 4 => 0x4044004
  | 5 => 0x40404040
  | _ => 0

private theorem approach (a : Wave x (site n) (25+26*n)) (j : Nat) (l : j≤5) :
    Band (run x j) (-3-↑((j+1)/2)) (phase (25+j)) 5 (flightEnd j) := by
  induction j with
  | zero =>
    have z := a.phase (r:=phase 25) (by unfold phase;omega)
    rw [show center (site n) (25+26*n)= -3 by unfold center site;omega,
      show (25+26*n)%26=25 by omega] at z
    exact z
  | succ j ih =>
    have tab : ∀i : Fin 5,Valid (phase (25+i.val)) (decide (i.val%2=0)) 5
        (flightEnd i.val) (flightEnd (i.val+1)) := by decide +kernel
    have z := (ih (by omega)).next (tab ⟨j,by omega⟩)
    dsimp only at z
    rw [show -3-(↑((j+1)/2):Int)-back (decide (j%2=0))= -3-↑((j+1+1)/2)
        by unfold back;split <;> simp_all only [decide_eq_true_eq] <;> omega,
      show phase (25+j)+39-back (decide (j%2=0))=phase (25+(j+1))
        by unfold phase back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at z
    exact z

private theorem off (g : (flightEnd 5).testBit (word x (-6) 5)=true) :
    sensor x≠note 5 := by
  have tab : ∀i : Fin 32,(flightEnd 5).testBit i.val=true →
      (i.val.testBit 0 || i.val.testBit 1)≠note 5 := by decide +kernel
  have a := tab ⟨word x (-6) 5,short ..⟩ g
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at a
  exact a

theorem spike (h : Armed x (site n)) (f : first x t) :
    sensor (run x (t+12))≠note (offset n+(t+12)) := by
  obtain ⟨k,e,rfl⟩ := (h.exact _).mp f
  have z := (h.start e).run (25+26*n)
  rw [Nat.zero_add] at z
  have g := (approach z 5 (by decide)).2
  rw [←run_add,←run_add,show 11*k+(25+26*n+5)=11*k+flightTime n+12 by unfold flightTime;omega] at g
  rw [shift (q:=5) (by unfold offset flightTime;omega)]
  exact off g

private theorem atBreak (a : 5≤t) (b : ∀j<t,sensor (run x j)=note (offset n+j))
    (c : sensor (run x t)≠note (offset n+t)) : early x t := by
  refine ⟨⟨a,?_⟩,fun i l => goodAt (n:=n) (fun j r => b _ (by omega))⟩
  rintro ⟨p,g⟩
  have u : p%11=(offset n+(t-5))%11 := by
    apply unique
    intro i l
    rw [←g i (by omega),←run_add,b _ (by omega),Nat.add_assoc]
  have y := g 5 (by decide)
  rw [←run_add,Nat.sub_add_cancel a] at y
  exact c (y.trans (shift (by omega)))

/-- The first bad window ends exactly twelve ticks after the first 0011. -/
theorem timing (h : Armed x (site n)) (f : first x t) : early x (t+12) :=
  atBreak (n:=n) (by omega) (fun _ l => before h f l) (spike h f)

theorem result (h : Armed x (site n)) :
    ((∃u,report x u) ↔ rings x) ∧ (repeats x ↔ rings x) := by
  have sound (a : ∃u,report x u) : rings x := by
    obtain ⟨u,l⟩ := a
    exact Classical.byContradiction fun b => silent h b u l
  have complete (a : rings x) : repeats x := by
    obtain ⟨k,e⟩ := earliest (h.detector.mp a)
    exact after h (h.report e)
  have one (a : repeats x) : ∃u,report x u := by
    obtain ⟨u,_,d⟩ := a 0
    exact ⟨u,d⟩
  exact ⟨⟨sound,fun a => one (complete a)⟩,⟨fun a => sound (one a),complete⟩⟩

theorem triggered (h : Armed x (site n)) :
    repeats x ↔ ∃k,low x (site n) k := (result h).2.trans h.heard

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
