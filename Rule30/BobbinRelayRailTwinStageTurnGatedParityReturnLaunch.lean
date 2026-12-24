import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnLive

/-!
One fixed receiver is loaded after the two-register debit and guard.
Every branch starts its own indefinitely growing word on the same exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def stock (c : Bool) := Reread.wire c (strip false)
def left := padded 0x55f68c349eae1 false

def rearCount (j : Nat) := j+reserve (j != 0)+3
def billing (j : Nat) (c : Bool) := delay (rearCount j) (j != 0) c
def frame (j : Nat) (c : Bool) := offset (rearCount j) (j != 0) c
def key (j : Nat) (c : Bool) := pick (rearCount j) (j != 0) c

def history (x : Tape) (n j : Nat) (c : Bool) :=
  anchor x n (rearCount j) (j != 0) c

theorem charged (j : Nat) : 2≤rearCount j := by unfold rearCount;omega

theorem aligned (j : Nat) (c : Bool) : frame j c%2=0 := by
  have q := (limits (j != 0) c (odd (rearCount j))).2.2.2.2.2
  have a := charged j
  unfold frame offset delay age pick
  generalize (entry (j != 0) c (odd (rearCount j)))=e at *
  unfold odd at q
  by_cases r : (e.ray+1)%2=1 <;> by_cases s : e.lag%2=1 <;>
    simp [r,s] at q <;> omega

theorem load : fillTrace Double.phase left=strip false := by
  let w : Nat := 0x1555555555555555555555f68c349eae1
  have y : ∀i : Fin 130,left i.val=w.testBit i.val := by decide +kernel
  exact connect (w:=w) (outside _ false) (fun i h => y ⟨i,h⟩)
    (by decide) rfl (by decide +kernel)

variable {x : Tape} {n B i j : Nat} {a c : Bool}

theorem ascent (r : x 0=true) (p : Reread.Ready x n (B+i) j a (stock c)) :
    Ascent (Double.config x n) (history x n j c) (billing j c) (frame j c) := by
  obtain ⟨h,d⟩ := p.across
  exact run (charged j) r h.backward d

theorem exteriors (p : Reread.Ready x n (B+i) j a (stock c)) :
    (∀z : Int,↑(n+407 : Nat)<z → Double.config x n z=false) ∧
    (∀r : Nat,Double.config x n (-908-↑r)=left r) ∧
    (∀z : Int,z≤ -959 → Double.config x n z=decide (z%2=0)) := by
  obtain ⟨h,d⟩ := p.across
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (charged j)
  have v : At (steps x 28) (n+1315) (train pulse (residual (j != 0) c) (rearCount j)) :=
    h.backward
  rw [e,Nat.add_comm 2 m] at v
  have u : At (steps x 28) (n+1315) Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++train pulse (residual (j != 0) c) m) v).1
  have l := peel u (load.trans d.symm)
  change drop (passes (steps x 28) 28) _=left at l
  rw [reverse_cancel] at l
  have q (r : Nat) : Double.config x n (-908-↑r)=left r := by
    rw [Double.config,RingScan.row,if_neg (by omega),
      show (-(-908-↑r-↑(n+407 : Nat)):Int).toNat=n+1315+r by omega]
    exact congrFun l r
  refine ⟨fun z h => RingScan.blank _ _ (by omega),q,?_⟩
  intro z g
  let i := (-908-z).toNat
  rw [show z= -908-↑i by unfold i;omega,q,left,padded,if_neg (by unfold i;omega),stripe]
  simp
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
