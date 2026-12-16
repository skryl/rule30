import Rule30.WatchHeadCanalWelcomeSignal

/-! A packet admitted on the chosen Solo port necessarily reaches
the same station, however far away that port was placed. The
high branch never changes the station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000

variable (t n : Nat) (x : Row)

def arrival := t+136+65*(Solo.Gate.hops t n-5)

theorem far :
    11≤Solo.Gate.hops t n ∧ ↑t+73<Solo.Gate.bound t n ∧ (73:Int)+136<Solo.Gate.port t n-32 := by
  cases t <;> simp only [Solo.Gate.bound,Solo.Gate.port,Solo.Gate.hops] <;> omega

theorem before (r : Nat) (l : r≤t+136) :
    line (Solo.Gate.stage t n x) r=field r 73 := by
  obtain ⟨_,a,b⟩ := far t n
  rw [line]
  by_cases z : r<t
  · rw [field,show 25*↑r=(0:Int)+25*↑r by omega,←Steer.run_wall]
    exact light_cone (fun i _ _ => Solo.Gate.lower t n x i (by omega))
  have h := Solo.Gate.ready t n x
  rw [show r=t+(r-t) by omega,run_add]
  have e : run (run (Solo.Gate.stage t n x) t) (r-t) 73=
      run (Steer.wall (Solo.Gate.port t n+116)) (r-t) 73 :=
    light_cone (fun i _ _ => h.lower _ (by omega))
  rw [e,Steer.run_wall]
  have v := (Solo.Gate.length t n).2.2
  unfold field Steer.wall Steer.base
  congr 2
  omega

theorem control (h : run x t (Solo.Gate.port t n)=true) : quiet (Solo.Gate.stage t n x) := by
  intro r
  by_cases a : r≤t+136
  · exact before _ _ _ _ a
  have e := Solo.Gate.ready t n x
  rw [h] at e
  let k := (r-(t+5))/11
  let d := (r-(t+5))%11
  have v : r=t+5+11*k+d ∧ d<11 := by unfold k d;omega
  have p := e.launch.repeat k
  change Steer.Present (run (run (run (Solo.Gate.stage t n x) t) 5) (11*k))
    (Solo.Gate.port t n+ -33+1*↑k) true at p
  have f := (far t n).2.2
  rw [line,v.1,run_add,run_add,run_add,p.shield _ _ (by omega)]
  have b := (Solo.Gate.length t n).2.2
  unfold field Steer.wall Steer.base
  congr 2
  omega

theorem send (h : run x t (Solo.Gate.port t n)=false) :
    Arrival (Solo.Gate.stage t n x) (arrival t n) := by
  have e := Solo.Gate.ready t n x
  rw [h] at e
  have p := e.launch
  change Steer.Present (run (run (Solo.Gate.stage t n x) t) 136) (Solo.Gate.port t n+ -46) false at p
  rw [←run_add] at p
  have b := (Solo.Gate.length t n).2.2
  have m := (far t n).1
  constructor
  · intro s l
    by_cases a : s≤t+136
    · exact before _ _ _ _ a
    let k := (s-(t+136))/65
    let d := (s-(t+136))%65
    let r := Solo.Gate.hops t n-k-4
    have v : s=t+136+65*k+d ∧ d<65 ∧ 2≤r := by
      unfold arrival at l
      unfold d r k
      omega
    have w := p.repeat k
    change Steer.Present (run (run (Solo.Gate.stage t n x) (t+136)) (65*k))
      (Solo.Gate.port t n+ -46+(-19)*↑k) false at w
    have g := Trace.single (k:=r) w v.2.1 (.inl (by omega))
    have f : Trace.flip r d=false := by rw [Trace.flip,if_neg (by omega)]
    rw [f,Bool.xor_false,
      show Solo.Gate.port t n+ -46+(-19)*↑k-(19*↑r+3)=73 by
        unfold Solo.Gate.port r k
        unfold arrival at l
        omega] at g
    rw [line,v.1,run_add,run_add,g]
    unfold field Steer.wall Steer.base
    congr 2
    omega
  · unfold edge arrival
    unfold Solo.Gate.port at b
    omega
  have w := p.repeat (Solo.Gate.hops t n-5)
  change Steer.Present (run (run (Solo.Gate.stage t n x) (t+136)) (65*(Solo.Gate.hops t n-5)))
    (Solo.Gate.port t n+ -46+(-19)*↑(Solo.Gate.hops t n-5:Nat)) false at w
  rw [←run_add,show Solo.Gate.port t n+ -46+(-19)*↑(Solo.Gate.hops t n-5:Nat)=95 by unfold Solo.Gate.port;omega] at w
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
