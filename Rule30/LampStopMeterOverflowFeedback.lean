import Rule30.LampStopMeterOverflowWire

/-!
The first high result controls an arbitrary stream of jobs. In the
XOR program each generated instruction becomes the next input.
Its single-cell cause at tick five also changes every later instruction.
Eventually periodic jobs give common periodic exterior words.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow.Coupling
open LampStop.Quint
open Wire.Stream (Feed Bits relay)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
set_option maxHeartbeats 13000000
set_option maxRecDepth 10000
set_option Elab.async false

def corrected (c : Choice) (f : Feed) (k : Nat) :=
  edited (stream c f k) 36 true

theorem adjusted (c : Choice) (f : Feed) (k : Nat) :
    Wire.Stream.Ready (run (corrected c f k) (boot c-5)) f 0 0 (!(send c k)) := by
  have d := receive c 0 (Wire.Stream.stock f 0 0) k true
  rw [Bool.xor_true] at d
  exact d

theorem flip (c : Choice) (f : Feed) (k : Nat) :
    corrected c f k=HiddenTile.Relay.put (run (stream c f k) 5) 42
      (!(run (stream c f k) 5 42)) := by
  funext i
  rw [corrected,edited,HiddenTile.Relay.put,show (36:Int)+6=42 by decide]
  split
  · rename_i g;rw [g,Bool.xor_true]
  rfl

theorem onward (c : Choice) (w : Bits) (k i : Nat) :
    let x := stream c (relay w) k
    let t := boot c+Wire.Stream.date i
    let p := Wire.Stream.point i
    run x t p=run x (boot c+522*(i+1)) (-208*↑(i+1:Nat)-4) ∧
    run (corrected c (relay w) k) (t-5) p=(!(run x t p)) := by
  dsimp only
  have a := (joint c (relay w) k).2.2
  have q := (Wire.Stream.command (adjusted c (relay w) k) i).2
  have v (b : Bool) (n : Nat) :
      Wire.Stream.value (relay w) 0 (!b) n=(!Wire.Stream.value (relay w) 0 b n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Wire.Stream.value,Wire.Stream.value,ih,Wire.Job.result,Wire.Job.result,relay]
      simp
  rw [Wire.Stream.point,Wire.Stream.date,(a i).2,(a (i+1)).1]
  rw [←run_add,Nat.zero_add,v,show (0:Int)-208*↑i-30= -208*↑i-30 by omega,
    show boot c-5+(522*i+42)=boot c+(522*i+42)-5 by unfold boot;omega] at q
  rw [q]
  simp [Wire.Stream.value,Wire.Job.result,Wire.Stream.relay]

private theorem ground (c : Choice) (f : Feed) (k t : Nat) (i : Int)
    (l : i+↑(boot c)+2*↑t≤0) :
    right (stream c f k) (boot c+t) i =
      right (Wire.Stream.start f (send c k)) t (i+↑(boot c)) := by
  rw [right,right,run_add,Int.natCast_add,←Int.add_assoc]
  apply light_cone
  intro z _ u
  exact begins c f k z (by omega)

theorem periodic (c : Choice) {f : Feed} {n p : Nat} (h : Wire.Stream.Repeats f n p) :
    ∃a d : Nat,0<d ∧ ∀k : Nat,
      (∀i : Int,i≤ -↑a → stream c f k (i-↑d)=stream c f 0 i) ∧
      (∀i : Int,74<i → stream c f k (i+20)=stream c f k i) := by
  let r := boot c+1044*(n+p)+14
  have close (i : Int) (l : i≤ -↑r) :
      right (stream c f 0) (boot c+522*(n+p)) i=
      right (stream c f 0) (boot c+522*n) (i+↑(730*p:Nat)) := by
    rw [ground _ _ _ _ _ (by unfold r at l;omega),ground _ _ _ _ _ (by unfold r at l;omega),
      show i+↑(730*p:Nat)+↑(boot c)=i+↑(boot c)+↑(730*p:Nat) by omega]
    exact h.close _ _ (by unfold r at l;omega)
  have a := h.1
  have q := determines (d:=730*p) (by omega) (t:=boot c+522*(n+p))
    (s:=boot c+522*n) (by omega) close
  obtain ⟨u,d,b,_,v⟩ := q.repeats
  refine ⟨r+u,d,b,fun k => ⟨?_,?_⟩⟩
  · intro i l
    rw [←v i (by omega)]
    exact independent c 0 _ k 0 _ (by omega) (by omega) (by omega)
  intro i l
  exact east c 0 _ k i (by omega)

end Rule30.Grid.Revisit.Visit.Three.Overflow.Coupling
