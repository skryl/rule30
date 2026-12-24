import Rule30.BobbinRelayRailTwinStageTurnGatedRearRun

/-!
A full pulse and nine more trits cross every command. This gives
exactly the same exterior phase on the initial row for every
operand, including at the first command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 79000000

def phase := pulse++pulse.take 9
def western (f : Program) (k : Nat) := Repeat.unscan phase (stock f k)

variable {x s : Tape} {n i j k l w : Nat} {a : Bool} {f : Program}

private theorem held (e : At x n phase) (b : Steady pulse pulse w l)
    (h : Window x n l w.testBit) : At x (n+l) phase := by
  obtain ⟨u,v⟩ := At.take (a:=pulse) (b:=pulse.take 9) e
  apply (b.sweep h u).extend
  have trim (l : Nat) : walk (pulse.take 9) w.testBit l=(walk pulse w.testBit l).take 9 := by
    induction l with
    | zero => rfl
    | succ l ih => rw [walk,ih,Primed.cross_take,walk]
  exact ((h.cycle u b.2).sweep v).trans (by rw [trim,b.1])

private theorem halfHeld {p c : Bool} (e : At x n phase) (d : drop x n=partWord c p s) :
    At x (n+979) phase ∧ drop x (n+979)=s := by
  obtain ⟨h,u⟩ := Stage.unpack d
  obtain ⟨v,t⟩ := Stage.unpack u
  refine ⟨?_,t⟩
  have r := held e (steadyBits c) h
  cases p
  · exact held (n:=n+266) (l:=713) r (w:=Race.minusBits) (by apply steady <;> decide +kernel) v
  exact held (n:=n+266) (l:=713) r (w:=Race.plusBits) (by apply steady <;> decide +kernel) v

private theorem nextHeld (e : At x n phase) (d : drop x n=stock f k) :
    At x (n+1958) phase ∧ drop x (n+1958)=stock f (k+1) := by
  obtain ⟨r,t⟩ := halfHeld (s:=partWord (f k).d true (stock f (k+1)))
    (p:=false) e (d.trans (expose f k))
  exact halfHeld r t

namespace Loaded

theorem begins (p : Loaded x n i j a (stock f 0)) :
    At (steps x 24) (n+467) phase ∧ drop (steps x 24) (n+467)=stock f 0 := by
  obtain ⟨u,t⟩ := ready p.ends p.fixed p.supply
  have h := history p.ends p.fixed
  exact ⟨(u.sweep h).trans (by cases (j != 0) <;> decide +kernel),t⟩

theorem west (p : Loaded x n i j a (stock f 0)) (k : Nat) :
    drop x (n+467+1958*k)=western f k := by
  have all (m : Nat) : At (steps x 24) (n+467+1958*m) phase ∧
      drop (steps x 24) (n+467+1958*m)=stock f m := by
    induction m with
    | zero => exact p.begins
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact nextHeld ih.1 ih.2
  obtain ⟨h,d⟩ := all k
  change trace (steps x 24) (n+467+1958*k) 24=phase at h
  rw [western,←d,Repeat.before,h,Repeat.unpacked]

theorem common (p : Loaded x n i j a (stock f 0)) (k r : Nat) :
    config x n (-↑(1958*k+r : Nat))=western f k r := by
  rw [config,RingScan.row,if_neg (by omega),
    show (-(-↑(1958*k+r : Nat)-↑(n+467 : Nat)):Int).toNat=n+467+1958*k+r by omega]
  exact congrFun (p.west k) r

theorem east (x : Tape) (n : Nat) (r : Int) (l : ↑(n+467 : Nat)<r) :
    config x n r=false := by
  rw [config,RingScan.row,if_pos (by omega)]

end Loaded

def repeatCode (q : Code) : Program := fun _ => q

theorem periodic {q : Code} (p : Loaded x n i j a (stock (repeatCode q) 0)) (r : Nat) :
    config x n (-↑(1958+r : Nat))=config x n (-↑r) := by
  have h : western (repeatCode q) 1=western (repeatCode q) 0 := rfl
  have u := p.common 1 r
  have v := p.common 0 r
  rw [h,Nat.mul_one] at u
  rw [Nat.mul_zero,Nat.zero_add] at v
  exact u.trans v.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
