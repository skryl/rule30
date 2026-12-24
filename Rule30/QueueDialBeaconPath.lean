import Rule30.QueueDialBeaconRear

/-! Start all head observations at the stationary trigger. The front
gauge and requested moving taps remain external. The rear uses only
the marker and chase protocol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 650000

def sample (x : Row) (d t j : Nat) : Option Bool :=
  Pin.answer (run x (d+t) (↑t+Pin.clock.tap (j+1))) (run x (d+t) (↑t+Pin.clock.tap (j+2)))

theorem read (w : Word) (t j : Nat) :
    sample (code.row w) (delay w) t j=Pin.sample (Pin.seed w) t j := by
  rw [sample,run_add,ready];rfl

def move (q : Wall) (s h : Nat) (b : Bool) (v : Word) (d : Nat) (a : Wall) :=
  ∃u k,Gauge.laps h (Pin.price b) u ∧ write q (s+u) v k a ∧ d=u+k

theorem moved (q : Wall) (s h : Nat) (b : Bool) (v : Word) (d r : Nat) (g : q.active s) :
    (∃a,move q s h b v d a ∧ a.width=r) ↔ Pin.lapse h q.width b v d r := by
  constructor
  · rintro ⟨a,⟨u,k,l,y,z⟩,f⟩
    exact ⟨u,k,l,(written _ _ _ _ _ (later _ _ _ g)).mp ⟨a,y,f⟩,z⟩
  rintro ⟨u,k,l,y,z⟩
  obtain ⟨a,f,e⟩ := (written _ _ v k r (later q s u g)).mpr y
  exact ⟨a,⟨u,k,l,f,z⟩,e⟩

def path (p : CTS.Program) (x : Row) (d : Nat) : Nat → Nat → Wall → Prop
  | 0,t,q => t=4 ∧ armed d q
  | n+1,t,q => ∃s a b u,path p x d n s a ∧ sample x d s (3*n)=some b ∧
      move a (d+s) (2^(3*n)) b (production p (3*n) b) u q ∧ t=s+u

theorem current (p : CTS.Program) (x : Row) (d n t : Nat) (q : Wall)
    (h : path p x d n t q) : q.active (d+t) := by
  induction n generalizing t q with
  | zero =>
    obtain ⟨_,g⟩ := h
    exact (readyAfter _ _ _ g).1
  | succ n ih =>
    obtain ⟨s,a,b,u,y,_,⟨z,k,_,f,rfl⟩,rfl⟩ := h
    rw [←Nat.add_assoc d s,←Nat.add_assoc]
    exact active _ _ _ _ _ (later _ _ _ (ih _ _ y)) f

variable (p : CTS.Program) (w : Word)

theorem route (g : w≠[]) (n t r : Nat) :
    (∃q,path p (code.row w) (delay w) n t q ∧ q.width=r) ↔ Pin.here p w n t r := by
  induction n generalizing t r with
  | zero =>
    constructor
    · rintro ⟨q,⟨e,h⟩,rfl⟩
      exact ⟨e,(readyAfter _ 0 _ h).2.trans (doubles w g)⟩
    rintro ⟨e,rfl⟩
    exact ⟨_,⟨e,initial _⟩,(readyAfter _ 0 _ (initial _)).2.trans (doubles w g)⟩
  | succ n ih =>
    constructor
    · rintro ⟨q,⟨s,a,b,u,y,z,f,e⟩,rfl⟩
      rw [read] at z
      exact ⟨s,a.width,b,u,(ih ..).mp ⟨a,y,rfl⟩,z,
        (moved _ _ _ _ _ _ _ (current _ _ _ _ _ _ y)).mp ⟨q,f,rfl⟩,e⟩
    rintro ⟨s,k,b,u,y,z,f,e⟩
    obtain ⟨a,v,rfl⟩ := (ih ..).mpr y
    obtain ⟨q,l,h⟩ := (moved _ _ _ _ _ _ _ (current _ _ _ _ _ _ v)).mpr f
    exact ⟨q,⟨s,a,b,u,v,by rw [read];exact z,l,e⟩,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
