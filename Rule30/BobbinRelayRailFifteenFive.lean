import Rule30.BobbinRelayRailFifteen

/-!
A five-trit restriction for sharper certificates. The bit set below
contains the all-cold start and is closed under each horizontal bit.
No exact characterization of infinite input traces is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def number : Trace → Nat
  | [] => 0
  | a::t => (match a with | cold => 0 | warm => 1 | hot => 2) * 3^t.length + number t

def legal5 (z : Trace) : Bool :=
  (0x6a18a00d68038ba50071751c5a28000000d20038ba8e071400000029001c5 : Nat).testBit (number z)

set_option maxRecDepth 8192 in
theorem closed5 : ∀ a b c d e : Fin 3, ∀ x : Bool,
    let z := [trit a,trit b,trit c,trit d,trit e]
    legal5 z=true → legal5 (cross z x)=true := by
  decide +kernel

theorem digits5 (q : Carry) : ∃i,trit i=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem move5 (a b c d e : Carry) (x : Bool) :
    legal5 [a,b,c,d,e]=true → legal5 (cross [a,b,c,d,e] x)=true := by
  obtain ⟨a,rfl⟩ := digits5 a
  obtain ⟨b,rfl⟩ := digits5 b
  obtain ⟨c,rfl⟩ := digits5 c
  obtain ⟨d,rfl⟩ := digits5 d
  obtain ⟨e,rfl⟩ := digits5 e
  exact closed5 a b c d e x

theorem five (x : Tape) (n : Nat) : legal5 (trace x n 5)=true := by
  induction n with
  | zero => rw [Profile.begin];decide +kernel
  | succ n ih =>
    rw [one]
    exact move5 (state x n) (state (scan x) n) (state (passes x 2) n)
      (state (passes x 3) n) (state (passes x 4) n) (x n) ih

def lastFive (z : Trace) := if z.length<5 then lawful z else legal5 (z.drop (z.length-5))

theorem lastFive_ok : Sound lastFive := by
  intro x n k
  rw [lastFive,size]
  split
  · exact valid _ _ _
  · rename_i h
    have g : trace x n k=trace x n (k-5) ++ trace (passes x (k-5)) n 5 :=
      (congrArg (trace x n) (show k=k-5+5 by omega)).trans (join _ _ _ _)
    have a : (trace x n (k-5)).length=k-5 := size _ _ _
    have z := @List.drop_left Carry (trace x n (k-5)) (trace (passes x (k-5)) n 5)
    rw [a] at z
    rw [g,z]
    exact five _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
