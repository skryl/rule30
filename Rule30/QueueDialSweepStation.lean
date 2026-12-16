import Rule30.QueueDialSweepClock

/-! No detector dependencies on rank, epoch, label or width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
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
open HiddenTile
set_option maxRecDepth 4096

theorem safe (n : Nat) : contact n<links n := by unfold links;omega
theorem center (n : Nat) : hub n-41*↑(links n)=0 := by unfold hub;omega

variable (w : Word) (b : Bool)

theorem alarm (h : Parity.bit w b=false) :
    First (start w b) 0 (report w.length) ∧ Broken (movie w b) 0 (report w.length+1) := by
  have a := atHub w b
  have q := Copper.announce a (Copper.clean a.1 (safe _)) ((measured w b).trans h)
  rw [center] at q
  exact q

theorem silent (h : Parity.bit w b=true) (t : Nat) : ¬hit (movie w b t) 0 := by
  have a := atHub w b
  by_cases g : t<contact w.length
  · obtain ⟨_,_,_,z⟩ := Copper.clean a.1 (safe _)
    rw [center] at z
    exact z _ g
  rw [movie,show t=contact w.length+(t-contact w.length) by omega,run_add,←center w.length]
  exact (a.block ((measured w b).trans h)).1 _ _

theorem heartbeat : Failed (movie w b) 0 ↔ Parity.bit w b=false := by
  have a := atHub w b
  have q := Copper.inTime a (Copper.clean a.1 (safe _))
  rw [center] at q
  exact q.trans (by change movie w b _ _=_ ↔ _;rw [(measured w b)])

theorem west : Lower (start w b) (-328) 0 := by
  have a := Coupler.downstream (Copper.rewound (atHub w b).1) 9
  rw [show hub w.length-41*↑(contact w.length)-41*↑(9:Nat) = -328 by unfold hub links;omega] at a
  exact a.phase (by decide)

theorem east (i : Int) (l : Frontier.crown w.length-shift w.length<i) : start w b i=false := by
  rw [start,Copper.place,header _ _ _ (by omega),Frontier.train,if_neg (by unfold Frontier.crown at l;omega),
      if_neg (by unfold Frontier.crown at l;omega),decide_eq_false (by omega)]

theorem installed (u : Word) : encode.row u=start u.tail (u.headD false) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  generalize u.tail=v
  generalize u.headD false=a
  by_cases h : i≤ -328
  · rw [if_pos (by omega),wall_read]
    have z := west v a (-327-i-1).toNat
    rw [show -328-↑(-327-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show -327+↑(i- -327).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,span,top] at g
  rw [east _ _ i (by omega)]
  simp [Period.read]

theorem verdict :
    let halt := Halts CTS.next CTS.halted (Copper.Pad.first (Frontier.data w b))
    (Watched.alarm.eventually (start w b) ↔ halt) ∧ (Failed (movie w b) 0 ↔ halt) := by
  dsimp only
  rw [Frontier.halting,heartbeat]
  simp only [Detector.eventually,atZero]
  cases h : Parity.bit w b
  · exact ⟨iff_of_true ⟨_,(alarm w b h).1.1⟩ rfl,True.intro⟩
  exact ⟨iff_of_false (fun ⟨t,x⟩ => silent w b h t x) (by decide),True.intro⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
