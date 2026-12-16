import Rule30.TagRelayApexTrioPilotStream

/-! One fixed column and 26 relative sample times. The first 22
recognize a physical visit to register five. Four further probes
identify precisely the marked visit of a whole table, rejecting
every intermediate visit to five. -/
namespace Rule30.TagRelay.Apex.Trio.Pilot
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed)
open Beacon.Long (Fits Frame length test)
open Fixed (tone baseline)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private theorem bridge (p : Sixteen.Switch.Program) (d : Bridge.gap p=2089)
    (e : Bridge.date p=26612) : Fits 15 (Bridge.command p) := by
  intro x y i g
  change Ready x (Bridge.drive p y) i at g
  rw [Bridge.drive,Cross.issue,d] at g
  change Frame 15 x (Bridge.date p) i
  rw [e]
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

theorem fits (c : Letter) : Fits 15 (command c) := by
  cases c <;> apply bridge <;> rfl

def event (x : Row) (t : Nat) :=
  test 15 false x t ∧
  run x (t+159678) sensor=true ∧ run x (t+372574) sensor=true ∧
  run x (t+532246) sensor=true ∧ run x (t+745142) sensor=true

variable {f : Source} {x : Row} {i : Nibble}

theorem pulse (h : Ready x (Stream.tape (program f) 0) i) (n : Nat) :
    run x (26612*n+2115) sensor=true ↔ micro f i n=5 := by
  obtain ⟨d,u,_,_,a⟩ := Beacon.Long.frame (m:=15) h (fun _ => fits _) n
  have z := a 2115 (by unfold length at u;omega)
  rw [clock,←run_add] at z
  rw [z,tone,show baseline 2115=false by decide +kernel]
  simp [micro]

theorem alarm (h : Ready x (Stream.tape (program f) 0) i) (t : Nat) :
    event x t ↔ ∃n,t=23072604*n+374677 ∧ state f i n=5 := by
  have e (k : Nat) : event x (26612*k+2109) ↔ signature f i k := by
    have a : test 15 false x (26612*k+2109) ↔ micro f i k=5 := by
      rw [Beacon.Long.stream h (fun _ => fits _)]
      constructor
      · rintro ⟨n,d,g⟩
        rw [clock] at d
        rwa [show k=n by omega]
      exact fun g => ⟨k,by rw [clock],g⟩
    unfold event signature
    rw [a,show 26612*k+2109+159678=26612*(k+6)+2115 by omega,
      show 26612*k+2109+372574=26612*(k+14)+2115 by omega,
      show 26612*k+2109+532246=26612*(k+20)+2115 by omega,
      show 26612*k+2109+745142=26612*(k+28)+2115 by omega,
      pulse h,pulse h,pulse h,pulse h]
  constructor
  · intro g
    obtain ⟨k,rfl,_⟩ := (Beacon.Long.stream h (fun _ => fits _) false t).mp g.1
    rw [clock,e,signed] at g
    obtain ⟨n,rfl,s⟩ := g
    exact ⟨n,by rw [clock];omega,s⟩
  rintro ⟨n,rfl,s⟩
  rw [show 23072604*n+374677=26612*(867*n+14)+2109 by omega,e,signed]
  exact ⟨_,rfl,s⟩

theorem execute (f : Source) (i : Nibble) (t : Nat) :
    event (Stream.input (program f) i) t ↔ ∃n,t=23072604*n+374677 ∧ state f i n=5 :=
  alarm (f:=f) (placed _ _) t

theorem landed (h : Ready x (Stream.tape (program f) 0) i) (n : Nat) :
    Ready (run x (23072604*n)) (Stream.tape (program f) (867*n)) (state f i n) := by
  have a := Stream.resume h (867*n)
  rw [clock,show 26612*(867*n)=23072604*n by omega] at a
  rw [←boundary]
  exact a

end Rule30.TagRelay.Apex.Trio.Pilot
