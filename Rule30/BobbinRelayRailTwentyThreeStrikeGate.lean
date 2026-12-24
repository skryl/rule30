import Rule30.BobbinRelayRailTwentyThreeStrikeClock
import Rule30.BobbinRelayRailTwentyThreeStrikeFire

/-! Every contact changes the stored bit or the condition for a toggle of its immediate neighbor. The next physical gate uses both results. The comparison row is only a reference for identifying the first change. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {a : Data} {i t k : Nat}

def delta (x y : Row) (i t : Nat) (j : Int) :=
  sample x i t j ^^ sample y i t j

def event (x : Row) (a : Data) (i t : Nat) :=
  let c := command (sample x i t)
  let d := command (sample (idle a) i t)
  (c.1 ^^ d.1,c.2 ^^ d.2)

theorem Contact.nonempty (q : Contact x a i t) :
    event x a i t ≠ (false,false) := by
  have z := q.changed
  unfold intact at z
  exact (show ∀u v : Bool × Bool, u≠v → (u.1 ^^ v.1,u.2 ^^ v.2)≠(false,false)
    by rintro ⟨a,b⟩ ⟨c,d⟩;revert a b c d;decide) _ _ z

theorem Contact.gate (q : Contact x a i t) (e : ∀j≤0,x j=idle a j) :
    delta x (idle a) i (t+1) 0=(event x a i t).1 ∧
    delta x (idle a) i (t+1) (-1)=((event x a i t).2 && !sample x i t 0) := by
  have eq := q.fresh e
  unfold delta event
  dsimp only
  rw [(write x _ _).1,(write (idle a) _ _).1,(write x _ _).2,(write (idle a) _ _).2,
    eq 0 (by decide),eq (-1) (by decide)]
  exact (show ∀u v : Bool × Bool,∀p r : Bool,
    ((p ^^ u.1) ^^ (p ^^ v.1))=(u.1 ^^ v.1) ∧
    ((r ^^ (p || u.2)) ^^ (r ^^ (p || v.2)))=((u.2 ^^ v.2) && !p) by
      rintro ⟨a,b⟩ ⟨c,d⟩;revert a b c d;decide) _ _ _ _

theorem Contact.reuse (q : Contact x a i t) (e : ∀j≤0,x j=idle a j) :
    let u := sample x i (t+1)
    let v := sample (idle a) i (t+1)
    u (-2)=v (-2) ∧
    sample x i (t+2) (-2)=(v (-2) ^^ (u (-1) || u 0)) ∧
    delta x (idle a) i (t+2) (-2)=((u (-1) || u 0) ^^ (v (-1) || v 0)) := by
  have eq := q.fresh e
  have g : sample x i (t+1) (-2)=sample (idle a) i (t+1) (-2) := by
    rw [tick,tick (idle a),eq _ (by decide),eq _ (by decide),eq _ (by decide)]
  have f (y : Row) : sample y i (t+2) (-2)=
      (sample y i (t+1) (-2) ^^ (sample y i (t+1) (-1) || sample y i (t+1) 0)) :=
    tick _ i (t+1) (-2)
  dsimp only
  refine ⟨g,(f x).trans (by rw [g]),?_⟩
  rw [delta,f x,f (idle a),g]
  exact (show ∀a b c : Bool,((a ^^ b) ^^ (a ^^ c))=(b ^^ c) by decide) _ _ _

theorem Contact.signal (q : Contact x a i t) (e : ∀j≤0,x j=idle a j) :
    alarm (sample x i t)=true ∧ decode (sample x i t)=Watch.state (a i) t ∧
    ∀u<t,alarm (sample x i u)=false := by
  refine ⟨(detects e q.before).mpr q.changed,intact.read e q.before,?_⟩
  intro u v
  have f := detects (i:=i) (t:=u) e (fun j l => q.before j (by omega))
  exact Bool.eq_false_iff.mpr (fun b => (f.mp b) (q.before _ v))

theorem silent (a : Data) (i t : Nat) : alarm (sample (idle a) i t)=false := by
  have s : ∀j≤0,idle a j=idle a j := fun _ _ => rfl
  exact Bool.eq_false_iff.mpr (fun p =>
    ((detects (i:=i) (t:=t) s (fun _ _ => rfl)).mp p) rfl)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
