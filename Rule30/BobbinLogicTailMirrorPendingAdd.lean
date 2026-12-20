import Rule30.BobbinLogicTailMirrorPendingEarly

/-! A pending date acts as an independent addend check. The first
instruction subtracts its actual elapsed age from that date. A fresh
clock inside the returned word compares the remaining time to k. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending.Add
set_option Elab.async false

def extra (h : Nat) := 5*h+6
def fresh (w : Tape) (k : Nat) := memory 4 w++timer (15*k+2) (trigger signalL)
def field (w : Tape) (k : Nat) := code (timer 2 (fresh w k))
def initial (w : Tape) (k n m h : Nat) :=
  pending (field w k) (idleAge n) (idleAge m) (delay (extra h)) (trigger signalR)

theorem peelTwo (v : Tape) : turns ⟨4,timer 2 v⟩ 2=⟨4,v⟩ := by
  change turn (send 4 ((timer 1 v).flatMap higher))=_
  rw [peel]
  exact peel v

theorem remaining (w : Tape) (k n j : Nat) :
    turns (initial w k n n (n+j)) (3*(idleAge n+1)+7)=
      ⟨4,fresh w k++timer (15*j+2) (trigger signalR)⟩ := by
  have d : delay (extra (n+j))=delay (idleAge n)+(15*j+2+2+1+1) := by
    unfold delay extra idleAge;omega
  rw [initial,field,d,show 3*(idleAge n+1)+7=3*(idleAge n+1)+5+2 by omega,
      turns.add,resumed,timers (15*j+2) 2]
  rw [show timer (15*j+2) (timer 2 (trigger signalR))=timer 2 (timer (15*j+2) (trigger signalR))
    by rw [←timers,←timers,Nat.add_comm]]
  rw [←join]
  exact peelTwo _

theorem raceStart {w : Tape} (a : Over West w) (k j : Nat) :
    turns (Race.start w (idleAge k) (idleAge j)) 12=
      ⟨4,fresh w k++timer (15*j+2) (trigger signalR)⟩ := by
  have d (x : Nat) : delay (idleAge x)=12+(15*x+2) := by unfold delay idleAge;omega
  have z : Over (Safe 4) w := fun i e => (show ∀i,West i → Safe 4 i by decide) i (a i e)
  rw [Race.start,left,Race.right,d,d,timers,timers 12 (15*j+2),←join,held z]
  have m : turns ⟨4,w⟩ 12=⟨4,memory 4 w⟩ := age (payload a) 4
  rw [m,fresh,List.append_assoc]

theorem reroute {w : Tape} (a : Over West w) (k n j : Nat) :
    turns (initial w k n n (n+j)) (3*(idleAge n+1)+7)=
      turns (Race.start w (idleAge k) (idleAge j)) 12 := by
  rw [remaining,raceStart a]

theorem rejected (w : Tape) (k n m h : Nat) (e : ¬(n=m ∧ n≤h)) :
    ¬drains (initial w k n m h) := by
  by_cases l : h<min n m
  · apply before (legal _) (active _)
    · unfold delay extra idleAge;omega
    unfold delay extra idleAge;omega
  apply unequal (legal _) (active _)
  · unfold idleAge;omega
  unfold delay extra idleAge;omega

theorem launch (s : State) (k n : Nat) :
    turns (initial (Race.data s) k n n (n+k)) (15*n+15*k+29)=s := by
  have t : 15*n+15*k+29=3*(idleAge n+1)+7+(15*k+7) := by unfold idleAge;omega
  rw [t,turns.add,reroute (Race.legal _),←turns.add,
      show 12+(15*k+7)=3*(idleAge k+1)+4 by unfold idleAge;omega]
  exact Race.launch s k

theorem gate (s : State) (k n m h : Nat) :
    drains (initial (Race.data s) k n m h) ↔ n=m ∧ n+k=h ∧ drains s := by
  by_cases e : n=m ∧ n≤h
  · obtain ⟨rfl,t⟩ := e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [Depth.drop _ (3*(idleAge n+1)+7),reroute (Race.legal _),←Depth.drop]
    by_cases g : k=j
    · subst j;rw [Depth.drop _ (3*(idleAge k+1)+4),Race.launch];simp
    exact iff_of_false (Race.unequal (Race.legal _) (Race.active _) _ _
      (by unfold idleAge;omega)) (fun z => g (Nat.add_left_cancel z.2.1))
  exact iff_of_false (rejected _ _ _ _ _ e) (fun z => e ⟨z.1,by omega⟩)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending.Add
