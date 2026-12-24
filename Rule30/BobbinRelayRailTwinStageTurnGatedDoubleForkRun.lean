import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleFork

/-!
The modified count drives a fresh register on uniform stock.
After the legal subtraction every later moving sample on the given
line returns the result of that second test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Rule30.Grid.Revisit.ClockRail.Machine

namespace Fork

def output (k m : Nat) : Value := ⟨if k=0 then 0 else m,Restart.bit k⟩
def probeAt (y : Row) (B m : Nat) :=
  Rule30.run y (1678+15*B+495*m) (15*(B:Int)-290-218*↑m)
def initial (N i j : Nat) := config (prepare
  (Exact.reference N i j) (Exact.width N i j) (Exact.phase N i j) (supply (Exact.bias N)))
  (Exact.width N i j)

variable {x : Tape} {n B i j k m r d N : Nat} {a : Bool}

theorem run (p : Loaded x n (B+i) j a (supply B)) (l : Rear.cost j≤i) (m : Nat) :
    let v := output (i-Rear.cost j) m
    Primed (steps x (time B)) (n+2376+713*m) pulse (15*(33*m+v.i)) (lead v.b) ∧
    drop (steps x (time B)) (n+2376+713*m)=Race.tail := by
  induction m with
  | zero =>
    simp only [output,ite_self,Nat.mul_zero,Nat.add_zero]
    exact release p l
  | succ m ih =>
    obtain ⟨h,t⟩ := ih
    have e := Race.one (by omega) h (t.trans Race.Plain.next)
    have z (k : Nat) : 33*(m+1)+(output k (m+1)).i=
        33*m+(output k m).i+Race.gain false (output k m).b := by
      cases k <;> simp [output,Race.gain,Restart.bit] <;> omega
    dsimp only
    rw [Nat.mul_succ 713,←Nat.add_assoc,z]
    exact e

theorem read (p : Loaded x n (B+i) j a (supply B)) (l : Rear.cost j≤i) (m : Nat) :
    Seen x (1678+15*B+495*m) (n+2376+713*m) (output (i-Rear.cost j) m) := by
  obtain ⟨u,v⟩ := sample (by omega) (run p l m).1
  rw [show 1678+15*B+495*m=time B+15*(33*m) by unfold time tick;omega]
  constructor
  · intro r e
    rw [Nat.add_assoc (time B),steps_add]
    exact u r e
  rw [Nat.add_assoc (time B),Nat.add_assoc (time B),steps_add]
  exact v

theorem signal (p : Loaded x n (B+i) j a (supply B)) (l : Rear.cost j≤i) (h : 0<m) :
    probeAt (config x n) B m=Restart.bit (i-Rear.cost j) := by
  have u := (read p l m).1 0 (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.add_zero,←run_eq] at u
  dsimp only [atTime,Cascade.frame] at u
  rw [Int.zero_add] at u
  rw [probeAt,translate,
    show 15*(B:Int)-290-218*↑m-↑(n+407 : Nat)=
      ↑(1678+15*B+495*m : Nat)-↑(n+2376+713*m-1 : Nat) by omega,u]
  cases i-Rear.cost j <;> simp [output,Restart.bit,show 0≠m by omega]

theorem west (p : Loaded x n (B+i) j a (supply B)) :
    drop x (n+407)=Repeat.unscan phase (supply B) := by
  obtain ⟨u,v⟩ := p.crossing
  have e : trace (steps x 28) (n+407) 28=phase := (later u).2.earlier
  rw [←v,Repeat.before,e,Repeat.unpacked]

theorem periodic (p : Loaded x n (B+i) j a (supply B)) (r : Nat) :
    config x n (-↑(1969+713*time B+r : Nat))=Race.Lock.phase 13 r := by
  have a : Loaded (pairInput false false B (supply B)) (limit B)
      (B+(153*B+67)) 0 false (supply B) := by
    rw [show B+(153*B+67)=154*B+67 by omega]
    exact pairLoaded false false B _
  have t := Race.Lock.recover (release a (Nat.zero_le _)).2
  have same : Race.Lock.phase (time B)=Race.Lock.phase 13 := by
    unfold Race.Lock.phase Race.Lock.bits
    rw [show time B%15=13 by unfold time tick;omega]
  rw [show limit B+2376+713*time B=limit B+407+(1969+713*time B) by omega,
    Rec.split,west a,same] at t
  rw [config,RingScan.row,if_neg (by omega),
    show (-(-↑(1969+713*time B+r : Nat)-↑(n+407 : Nat)):Int).toNat=
      n+407+(1969+713*time B+r) by omega]
  change drop x (n+407) (1969+713*time B+r)=_
  rw [west p,←t]
  rfl

theorem both (u : i≤N) (v : j≤N) :
    let y := initial N i j
    let B := Exact.bias N
    (∀r≤j,readAt y (rearTime (Exact.budget N) r)=(r==j)) ∧
    (debitAt y B 0=false ↔ i=0 ∧ j≠0) ∧
    (Rear.cost j≤i → ∀m,0<m → probeAt y B m=Restart.bit (i-Rear.cost j)) := by
  have p := Exact.preparedFor u v (supply (Exact.bias N))
  exact ⟨fun _ l => rear p l (by unfold Exact.width last Stage.ray Exact.pre Exact.post Exact.budget;omega),
    debitHere p,fun l _ h => signal p l h⟩

end Fork

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
