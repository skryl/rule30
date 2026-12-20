import Rule30.GridRevisitClockRailCounterRestartScript
import Rule30.GridRevisitClockRailCounterRestartSync

/-!
The supplied marker occupies exactly one site. The whole program and
western continuation are common. After any valid finite script the
last live test selects a fast or a slow homogeneous outgoing front.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine.Restart
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

def delay (v : List Op) := 4+age v
def buffer (v : List Op) := (delay v+119)/120
def length (v : List Op) := 22+span v+11+713*buffer v
def result (v : List Op) (a : Bool) := (finish v (0,a)).1
def speedBit (v : List Op) (a : Bool) := bit (result v a)
def board (s : Nat) (v : List Op) (a : Bool) : Row := fun i =>
  if i≤(↑s:Int)-3 then Renew.adapter .keep (load v (pin Race.tail)) (↑s-3-i).toNat
  else if i=↑s-2 then a else false

theorem pinSite (s : Nat) (v : List Op) (a : Bool) : board s v a (↑s-2)=a := by
  rw [board,if_neg (by omega),if_pos rfl]

theorem shared (s : Nat) (v : List Op) (a b : Bool) (i : Int) (h : i≠↑s-2) :
    board s v a i=board s v b i := by simp [board,h]

variable {v w : List Op} {a p : Bool} {s : Nat}

theorem boot (s : Nat) (v : List Op) (a : Bool) (r : Nat) :
    At (steps (snapshot (board s v a) (s+r)) 4) (r+22) (0,a) (load v (pin Race.tail)) := by
  have d : drop (snapshot (board s v a) (s+r)) (r+2+1)=
      Renew.adapter .keep (load v (pin Race.tail)) := by
    funext j
    rw [drop,snapshot,board,if_pos (by omega),
      show (↑s-3-(↑(s+r:Nat)-↑(r+2+1+j:Nat)):Int).toNat=j by omega]
  have e : snapshot (board s v a) (s+r) (r+2)=a := by
    rw [snapshot,show (↑(s+r:Nat)-↑(r+2:Nat):Int)=↑s-2 by omega,pinSite]
  obtain ⟨u,t⟩ := Renew.release (by omega) d
  rw [e] at u
  exact ⟨by omega,u,t⟩

theorem stageAt (s : Nat) (h : Valid v (0,a)) (w : List Op) (r : Nat) :
    At (steps (snapshot (board s (v++w) a) (s+r)) (delay v))
      (r+22+span v) (finish v (0,a)) (load w (pin Race.tail)) := by
  have g := boot s (v++w) a r
  rw [split] at g
  rw [delay,steps_add]
  exact execute g h

theorem sends (s : Nat) (h : Valid v (0,a)) (r : Nat) :
    Post (steps (snapshot (board s v a) (s+r)) (delay v)) (r+22+span v+11)
      0 (speedBit v a) := by
  have g := stageAt s h [] r
  rw [List.append_nil,load] at g
  exact ⟨by omega,release g.1 g.2.1 g.2.2⟩

theorem mod15 (v : List Op) : delay v%15=4 := by
  induction v with
  | nil => rfl
  | cons o v ih =>
    have e : delay (o::v)=o.ticks+delay v := by
      simp [delay,age];omega
    rw [e]
    cases o <;> simp only [Op.ticks] <;> omega

theorem delivers (s : Nat) (h : Valid v (0,a)) :
    Cap.Line (board s v a) s (length v) (delay v) 11
      (gain false (speedBit v a)*buffer v) (speedBit v a) := by
  have d (r : Nat) : drop (snapshot (board s v a) (s+r)) (r+length v)=idle 11 := by
    have g := Sync.recover (sends s h r).2.2
    rw [length,buffer,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc,g,
      Lock.phase,Lock.bits,mod15]
    rfl
  refine ⟨⟨?_,11,d⟩,d⟩
  intro r
  have t := (sends s h r).later (buffer v)
  rw [pulseAt,Nat.zero_add] at t
  rw [length,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
  exact t

end Rule30.Grid.Revisit.ClockRail.Machine.Restart
