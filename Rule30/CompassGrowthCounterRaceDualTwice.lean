import Rule30.CompassGrowthCounterRaceDualPress

/-!
An explicit two-contact experiment. Force the upper terminal high.
The subsequent X tests use the unchanged raw receiver, including
the instruction that reaches zero. A single change at the receiver
then controls the stationary detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (lit bit)
open Center (word_bit)
open Center.Reverse (word short)
open Stop (detector)

variable {x y i : Nat}

theorem reached (g : y≤i) (a : i≤x) (b : Bool) :
    branchD x i (drainRow x y i b)=Two.step program (drain i (x-i)) := by
  obtain ⟨u,k⟩ := (postX g a b).write
  rw [branchD,u,k]
  by_cases e : i=x
  · subst i
    simp [Two.step,drain,program,bonus]
  simp [e,Two.step,drain,program,advance_phase,show x-i≠0 by omega,Nat.sub_sub]

theorem forceHigh (l : y≤x) (b : Bool) :
    let z := press y true (board x y b)
    (detector.eventually z ↔ out (phase x)=false) ∧
      (out (phase x)=false → Queue.Flare.first z (change x+26-clock y)) := by
  have a := order l
  have r : clock y+(change x-clock y)=change x := by unfold change;omega
  obtain ⟨p,q⟩ := atX l b
  cases h : out (phase x)
  · have f : Queue.Flare.first (run (press y true (board x y b)) (change x-clock y)) 26 :=
      p.sent (q.trans h)
    have u := f.shift (fun _ t => beforeX (by omega))
    rw [show change x-clock y+26=change x+26-clock y by omega] at u
    exact ⟨iff_of_true ⟨_,(Stop.fires _).mpr u.1⟩ rfl,fun _ => u⟩
  refine ⟨iff_of_false ?_ (by decide),fun e => by contradiction⟩
  rintro ⟨t,w⟩
  rw [Stop.fires] at w
  by_cases e : clock y+t≤change x
  · exact beforeX e w
  apply p.silent (q.trans h)
  exact ⟨t-(change x-clock y),by rw [←run_add,Nat.add_sub_of_le (by omega)];exact w⟩

theorem twiceEdited (l : y≤x) (b v : Bool) :
    let k := xTime x-clock y
    let z := press y true (board x y b)
    let f := Growth.replace (run z k) 12 v
    (∀ t≤k,¬lit (run z t)) ∧
    (detector.eventually f ↔ v=true) ∧ (v=true → Queue.Flare.first f 27) := by
  have a := order l
  have g : clock y+(xTime x-clock y)=xTime x := by unfold xTime;omega
  have q : clock y+(xTime x-clock y)≤change x := by rw [g];unfold xTime change;omega
  refine ⟨fun t u => beforeX (by omega),?_⟩
  apply (postX l (Nat.le_refl _) b).forced
  · have f := (atX l b).1
    rw [show change x-clock y=xTime x-clock y+1 by unfold change xTime;omega,run] at f
    exact f
  rw [Stop.fires];exact beforeX q

def firstRead (x y : Nat) (b v : Bool) :=
  run (press y v (board x y b)) (yTime y-clock y)

theorem forcedChoice (l : y≤x) (b p v : Bool) :
    branchY x y y p (firstRead x y b v)=if v then drain y (x-y) else stop (x-y) 0 := by
  have a := order l
  have u := room y
  have h : yTime y-clock y=208*clock y+25 := by unfold yTime;omega
  cases v
  · have q := (forceLow l b).1.2.2.2
    rw [show due y-clock y=yTime y-clock y+1 by unfold due yTime;omega,run] at q
    have f : yPulse (firstRead x y b false)=true := q
    rw [branchY,f,if_pos rfl,if_neg (by decide)]
  have k : yPulse (firstRead x y b true)=false := by
    rw [yPulse,firstRead,←show run (press y true (board x y b)) (yTime y-clock y+1)=
      step (run (press y true (board x y b)) (yTime y-clock y)) by rfl,
      upperEdge (by unfold right change yTime;omega),
      protectedTop (socket y b true).1 (socket y b true).2 _ (by omega),periodic,
      Queue.Flare.same (j:=26) (by unfold yTime clock;omega)]
    decide
  have f := ((socket y b true).1.protected (socket y b true).2 (208*clock y+25)).2
  rw [show (208*clock y+25)%11=3 by unfold clock;omega] at f
  have e : ∀ k : Fin 512,(Queue.Flare.shield 3).testBit k.val=true →
      k.val.testBit 3=k.val.testBit 4 := by decide +kernel
  have m := e ⟨word (run (press y true (rail y b)) (208*clock y+25)) (gate y) 9,short ..⟩ f
  dsimp only at m
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at m
  have w : yShield y (firstRead x y b true)=true := by
    rw [yShield,firstRead,h,upperEdge (by unfold right change gate Queue.Flare.gate;omega),
      upperEdge (by unfold right change gate Queue.Flare.gate;omega)]
    exact decide_eq_true m
  rw [branchY,k,if_neg (by decide),w,if_pos rfl,if_pos rfl]

theorem chain (l : y≤x) (b : Bool) :
    let z := board x y b
    (∀ v,branchY x y y (Select.spin b y) (firstRead x y b v)=
      if v then drain y (x-y) else stop (x-y) 0) ∧
    Queue.Flare.first (press y false z) (due y-clock y) ∧
    (∀ i,y≤i → i≤x → branchD x i (drainRow x y i b)=Two.step program (drain i (x-i))) ∧
    (detector.eventually (press y true z) ↔ accepts (x%12)) ∧
    (∀ v,detector.eventually (Growth.replace (drainRow x y x b) 12 v) ↔ v=true) :=
  ⟨forcedChoice l b _,forceLow l b,fun _ g a => reached g a b,((forceHigh l b).1).trans (releases x),
    fun v => (twiceEdited l b v).2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
