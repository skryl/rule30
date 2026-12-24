import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandPin

/-!
The growing register evolves by the selected operations at all prefix lengths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def East (x : Row) (o : Int) (w : Nat) := ∀i : Nat,x (o+↑i)=w.testBit i

def compute : List Op → Nat → Nat
  | [], w => w
  | c::cs, w => compute cs (transfer c w)

def launchWord (cs : List Op) (w : Nat) := load cs (seed w)

variable {x : Row} {o : Int} {c : Op} {cs ds : List Op} {w : Nat}

theorem launchData (cs : List Op) (w : Nat) : East (launchWord cs w) 0 w := by
  intro i
  rw [launchWord,load,if_neg (by omega),Int.zero_add]
  exact (launch w).1 i

theorem area (h : Ready x o (c::cs)) (e : East x o w) (i : Nat) :
    (join 1 9 (token c) w).testBit i=x (o-9+↑i) := by
  by_cases a : i<9
  · have q := join_left (L:=1) (j:=0) (x:=token c) (y:=w) (by decide) a
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    exact q.trans (read h a).symm
  have q := join_right (L:=1) (j:=0) (x:=token c) (y:=w) (show 9≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at q
  rw [q,←e,show o+↑(i-9:Nat)=o-9+↑i by omega]

theorem move (h : Ready x o (c::cs)) (e : East x o w) :
    East (Rule30.run x 8) (o-1) (transfer c w) := by
  intro i
  have q := clock _ _ _ (i+17) (fun j _ => area h e j) 8 i (by omega)
  rw [show o-9+↑i+↑(8:Nat)=o-1+↑i by omega] at q
  exact q.symm

theorem prefixRun (cs : List Op) (h : Ready x o (cs++ds)) (e : East x o w) :
    Ready (Rule30.run x (8*cs.length)) (o-↑cs.length) ds ∧
    East (Rule30.run x (8*cs.length)) (o-↑cs.length) (compute cs w) := by
  induction cs generalizing x o w with
  | nil => simpa [Rule30.run,compute] using And.intro h e
  | cons c cs ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,compute,show 8*(cs.length+1)=8+8*cs.length by omega,
      Rule30.run_add,show o-↑(cs.length+1:Nat)=o-1-↑cs.length by omega]
    exact ih (consume h) (move h e)

theorem strip (e : East x o w) :
    word x o 8=w%256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word,pack_bit,show 256=2^8 from rfl,Nat.testBit_mod_two_pow,e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
