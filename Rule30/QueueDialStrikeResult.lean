import Rule30.QueueDialStrikeEdit

/-! A fixed stationary report after source exhaustion on even parity, infinite silence on odd parity, and reversal on a diagnostic flip at the common decision site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096

theorem safe (n : Nat) : contact n<links n := by unfold links;omega
theorem center (n : Nat) : hub n-41*↑(links n)=0 := by unfold hub;omega

variable (w : Word) (b : Bool)

theorem alarm (h : Parity.bit w b=false) :
    First (start w b) 0 (report w.length) ∧ Broken (movie w b) 0 (report w.length+1) := by
  have a := atHub w b
  have q := Copper.announce a (Copper.clean a.1 (safe _)) ((measured w b).2.2.trans h)
  rw [center] at q
  exact q

theorem silent (h : Parity.bit w b=true) (t : Nat) : ¬hit (movie w b t) 0 := by
  have a := atHub w b
  by_cases g : t<contact w.length
  · obtain ⟨_,_,_,z⟩ := Copper.clean a.1 (safe _)
    rw [center] at z
    exact z _ g
  rw [movie,show t=contact w.length+(t-contact w.length) by omega,run_add,←center w.length]
  exact (a.block ((measured w b).2.2.trans h)).1 _ _

theorem heartbeat : Failed (movie w b) 0 ↔ Parity.bit w b=false := by
  have a := atHub w b
  have q := Copper.inTime a (Copper.clean a.1 (safe _))
  rw [center] at q
  exact q.trans (by change movie w b _ _=_ ↔ _;rw [(measured w b).2.2])

theorem lost (h : Parity.bit w b=false) (t : Nat) : ¬hit (test w b t) 0 := by
  by_cases g : t<contact w.length
  · exact editEarly w b _ g
  obtain ⟨a,e⟩ := receiver w b
  rw [h] at e
  unfold contact at g
  rw [test,if_neg (by omega),show t-pick w.length=6+(t-pick w.length-6) by omega,
    run_add,←center w.length]
  exact (a.block e).1 _ _

theorem gained (h : Parity.bit w b=true) :
    hit (test w b (report w.length)) 0 ∧ ∀t<report w.length,¬hit (test w b t) 0 := by
  obtain ⟨a,e⟩ := receiver w b
  rw [h] at e
  have z := (a.send e (links w.length)).1
  rw [center] at z
  constructor
  · rw [test,if_neg (by unfold report contact;omega),
      show report w.length-pick w.length=6+(72+129*links w.length) by unfold report contact;omega,
      run_add]
    exact z.1
  intro t l
  by_cases g : t<contact w.length
  · exact editEarly w b _ g
  unfold contact at g
  rw [test,if_neg (by omega),show t-pick w.length=6+(t-pick w.length-6) by omega,run_add]
  exact z.2 _ (by unfold report contact at l;omega)

theorem verdict :
    let halt := Halts CTS.next CTS.halted (Copper.Pad.first (Frontier.data w b))
    (Watched.alarm.eventually (start w b) ↔ halt) ∧
    (Failed (movie w b) 0 ↔ halt) ∧ ((∃t,hit (test w b t) 0) ↔ ¬halt) := by
  dsimp only
  rw [Frontier.halting,heartbeat]
  simp only [Detector.eventually,atZero]
  cases h : Parity.bit w b
  · exact ⟨iff_of_true ⟨_,(alarm w b h).1.1⟩ rfl,True.intro,
      iff_of_false (fun ⟨t,x⟩ => lost w b h t x) (fun f => f rfl)⟩
  exact ⟨iff_of_false (fun ⟨t,x⟩ => silent w b h t x) (by decide),True.intro,
    iff_of_true ⟨_,(gained w b h).1⟩ (by decide)⟩

theorem west : Lower (start w b) (-328) 0 := by
  have a := Coupler.downstream (Copper.rewound (atHub w b).1) 9
  rw [show hub w.length-41*↑(contact w.length)-41*↑(9:Nat) = -328 by unfold hub links;omega] at a
  exact a.phase (by decide)

theorem east (i : Int) (l : Frontier.crown w.length-shift w b<i) : start w b i=false := by
  rw [start,Copper.place,rail _ _ _ (by omega),Frontier.train,if_neg (by unfold Frontier.crown at l;omega),
      if_neg (by unfold Frontier.crown at l;omega),decide_eq_false (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
