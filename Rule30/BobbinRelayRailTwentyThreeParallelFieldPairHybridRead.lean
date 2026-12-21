import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybridLayout

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At the first report two other raw cells recover the new control pair. The
readout only uses the stage index and the position of the first high.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

private def laterPair : Bits → Trace
  | (false,false) => digits "2020212121222201"
  | (false,true) => digits "2020212121222021"
  | (true,false) => digits "2020212121212122"
  | (true,true) => digits "2020212002121222"

private theorem pins (a : Meter.Key) (hn : 2≤n) (d : drop x n=a.load s)
    (h : Meter.State x n 0 p) :
    steps x 15 (n+11)=p.1 ∧ steps x 13 (n+10)=(!p.2) := by
  have first : ∃u,a.word=false::u := by
    have g := a.footprint
    unfold Meter.Key.word at *
    cases e : Meter.recipe a.index with
    | nil => rw [e] at g;contradiction
    | cons b t => cases b <;> exact ⟨_,rfl⟩
  have v : Window x n 12 (Nat.testBit 0xe28) := by
    obtain ⟨u,e⟩ := first
    rw [Meter.Key.load,e] at d
    have da : drop x n=prefixTape [false] (prefixTape u (reserve 101 s)) := d
    obtain ⟨w,_⟩ := Stage.unpack da
    have r : ∀j : Fin 12,(Field.raw false).testBit j.val=Nat.testBit 0xe28 j.val := by
      decide +kernel
    exact fun j hj => (w j (by change j<14;omega)).trans (r ⟨j,hj⟩)
  have f : Mark x n (label p) := h.launch
  obtain ⟨b,c⟩ := p
  have l : 4≤(label (b,c)).length := by cases b <;> cases c <;> decide
  have g : examine 10 0xe28 [] (label (b,c)) (laterPair (b,c))=true := by
    cases b <;> cases c <;> decide +kernel
  have e : examine 9 0x628 [] (label (b,c)) (Meter.early (b,c))=true := by
    cases b <;> cases c <;> decide +kernel
  rw [past_irrelevant l _ _ _ (trace x n 4)] at g e
  have i : Mark x (n+11+1) (laterPair (b,c)) := ⟨examine_ok hn v rfl f.future g⟩
  have j : Mark x (n+10+1) (Meter.early (b,c)) := ⟨examine_ok hn (a.open d) rfl f.future e⟩
  cases b <;> cases c
  · exact ⟨extract i 15 (q:=warm) rfl,extract j 13 (q:=hot) rfl⟩
  · exact ⟨extract i 15 (q:=warm) rfl,extract j 13 (q:=warm) rfl⟩
  · exact ⟨extract i 15 (q:=hot) rfl,extract j 13 (q:=hot) rfl⟩
  · exact ⟨extract i 15 (q:=hot) rfl,extract j 13 (q:=cold) rfl⟩

def output (a : Script) (p : Bits) (j k : Nat) : Bits :=
  let site := -41+12*(k:Int)-87726*(j:Int)
  (Rule30.run (board a p) (77+12*k) (site-1),
   !Rule30.run (board a p) (75+12*k) (site-2))

theorem decode (a : Script) (p : Bits) (j : Nat) :
    output a p j (pulses a p j)=control a p j := by
  obtain ⟨h,d,_⟩ := arrival a p j _ (Nat.le_refl _)
  rw [Nat.sub_self] at h
  rw [ready a j] at d
  obtain ⟨b,c⟩ := pins (a j).key (by unfold ray;omega) d h
  let k := pulses a p j
  have u : atTime (boot a p) ((62+12*k)+15) (ray j+11)=(control a p j).1 := by
    rw [run_eq,steps_add]
    exact b
  have v : atTime (boot a p) ((62+12*k)+13) (ray j+10)=(!(control a p j).2) := by
    rw [run_eq,steps_add]
    exact c
  simp only [atTime,Cascade.frame,Int.zero_add] at u v
  rw [show 62+12*k+15=77+12*k by omega,
      show (↑(77+12*k:Nat)-↑(ray j+11:Nat):Int)= -41+12*(k:Int)-87726*(j:Int)-1 by
        unfold ray;omega] at u
  rw [show 62+12*k+13=75+12*k by omega,
      show (↑(75+12*k:Nat)-↑(ray j+10:Nat):Int)= -41+12*(k:Int)-87726*(j:Int)-2 by
        unfold ray;omega] at v
  change (_,_) = _
  exact Prod.ext u (congrArg Bool.not v |>.trans (Bool.not_not _))

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
