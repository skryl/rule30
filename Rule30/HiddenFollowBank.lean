import Rule30.HiddenFollowChain
import Rule30.HiddenIndexRegister

/-!
One address mark controls a hierarchy of recurring two-entry writes.
On each active digit the gate and the two signed entries recur every
p ticks. The actual address and write enable alternate. This property
is equivalent to the existing seven-site activation alarm. The alarm
does not signal completion of the chain or a program.
-/
namespace Rule30.HiddenFollow.Running
open HiddenTile HiddenTile.Relay HiddenSpark
open Ruler (frame)

variable {x : Row} {j : Int} {p r : Nat} {g : Gate}

def Alternates (x : Row) (j : Int) (p r : Nat) (g : Gate) :=
  ∀ m : Nat, let t := r+p*m
             let a := frame x t
             let b := frame x (t+p)
             g.Live a j ∧ g.left b j=g.left a j ∧ g.right b j=g.right a j ∧
             b j=(!a j) ∧ g.pick b j=(!g.pick a j) ∧
             (frame x (t+p+g.delay) (j-1)≠b (j-1) ↔ frame x (t+g.delay) (j-1)=a (j-1))

private theorem around (d : Digit x p j) (r m : Nat) :
    East (frame x (r+p*m)) (frame x r) j := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro i l
    rw [Nat.mul_succ,←Nat.add_assoc,(d.shift _).2 _ l,ih i l]

theorem Persistent.alternates (h : Persistent x) (d : Digit x p j) :
    ∃ r g, r<p ∧ Alternates x j p r g := by
  have positive : 0<p := by
    cases p with
    | zero =>
      have a := d.edge.1
      rw [Ruler.origin] at a
      exact False.elim (a rfl)
    | succ p => omega
  obtain ⟨t,g,_,_,live⟩ := h.request j true 0
  let r := t%p
  have base : g.Live (frame x r) j := by
    have z := around d r (t/p)
    rw [show r+p*(t/p)=t from Nat.mod_add_div _ _] at z
    exact live.copy (fun i l => (z i l).symm)
  refine ⟨r,g,Nat.mod_lt _ positive,fun m => ?_⟩
  have a := base.copy (around d r m)
  have e := d.shift (r+p*m)
  refine ⟨a,?_,?_,d.flip _,a.switch e,?_⟩
  · rw [Gate.left,Gate.left,e.2 _ (by omega)]
  · rw [Gate.right,Gate.right,e.2 _ (by omega)]
  rw [Ruler.add _ _ g.delay,Ruler.add _ _ g.delay]
  exact a.difference e

def physical (f : Data) (k : Nat) := run (HiddenIndex.ask f k) 2

theorem field (f : Data) (k : Nat) : Persistent (physical f k) := by
  intro j u
  let i := 26*(j.toNat:Int)+390*↑k+158
  refine ⟨i,17*u,by unfold i;omega,by omega,?_⟩
  rw [physical,HiddenIndex.select,HiddenIndex.load,motion,HiddenIndex.east _ _ (by unfold i;omega),
    ←idle,repeats,braid,lane,show ((i-10*↑(39*k:Nat))%26).toNat=2 by unfold i;omega]
  exact (show ∀ a : Bool, (clock a 0).testBit 2=true by decide) _

theorem bank (f : Data) (k : Nat) (a : f k=true) (i : Nat) :
    ∃ r g, r<period i ∧ Alternates (physical f k) (HiddenIndex.tap f k i) (period i) r g :=
  (field f k).alternates (HiddenIndex.register f k a i)

theorem alarm (f : Data) (k : Nat) :
    detector.eventually (HiddenIndex.ask f k) ↔
    ∀ i : Nat, ∃ j r g, r<period i ∧ Alternates (physical f k) j (period i) r g := by
  rw [HiddenIndex.index]
  constructor
  · exact fun a i => ⟨_,bank f k a i⟩
  intro h
  cases a : f k
  · obtain ⟨j,r,g,_,b⟩ := h 0
    have v := (b 0).2.2.2.1
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_comm r (period 0),Ruler.add,physical,
      show period 0=17*4 by decide,HiddenIndex.frozen f k a] at v
    cases q : frame (run (HiddenIndex.ask f k) 2) r j <;> rw [q] at v <;> contradiction
  rfl

end Rule30.HiddenFollow.Running
