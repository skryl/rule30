import Rule30.BobbinLogicReturnBroadcastMix

/-! Each input provides its own deadline, bit and final program.
A pending timer advances independently on every round. A pulse from
either side also lowers its record of how many other events remain.
The last sender knows to print its own program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false

structure Event where
  date : Nat
  bit : Bool
  code : Tape
deriving DecidableEq, Repr

def earlier (d : Nat) (e : Event) : Event := {e with date:=e.date-d}

def pending (d : Nat) (xs : List Event) := ∀e∈xs,d≤e.date

def rest (k : Nat) : Mode → Nat
  | .idle => k
  | _ => k-1

def timer (a : Bool) (w : Tape) : Nat → Nat → Tape
  | 0,k => Race.Merge.fire ((if k=0 then w else [])++ticks 1 a.toNat)
  | n+1,k => delay fun t => timer a w n (rest k t)

def putEvent (k : Nat) (e : Event) := timer e.bit e.code e.date k
def ready (k x : Nat) (xs : List Event) (u : Tape) :=
  Mix x (xs.map (putEvent k)) u

variable {x y k d : Nat} {xs ys : List Event} {e : Event} {u v : Tape}

theorem tick (k : Nat) (t : Mode) (a : 1≤e.date) :
    Sends (wave t) (putEvent k e) (wave t) (putEvent (rest k t) (earlier 1 e)) := by
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm] at h
  unfold putEvent earlier
  simp only [h,Nat.add_sub_cancel]
  rw [timer]
  exact later _ t

theorem ready.pass (g : ready k x xs u) (p : pending 1 xs) (t : Mode) :
    ∃v,Sends (wave t) u (wave t) v ∧ ready (rest k t) (scale t*x) (xs.map (earlier 1)) v := by
  unfold ready
  rw [List.map_map]
  exact Mix.pass (g:=putEvent k) t g (fun e h => tick k t (p e h))

theorem quiet (g : ready k x xs u) (p : pending 1 xs) :
    ∃v,turns ⟨4,u⟩ 29=⟨4,v⟩ ∧ ready k x (xs.map (earlier 1)) v := by
  obtain ⟨v,h,z⟩ := g.pass p .idle
  rw [scale,Nat.one_mul] at z
  refine ⟨v,?_,z⟩
  have a := Scale.closes (p:=4) (q:=4) (i:=wave .idle) (a:=u) (by rw [h.1];rfl)
  rw [h.2] at a
  exact a

theorem shift (a b : Nat) (e : Event) :
    earlier b (earlier a e)=earlier (a+b) e := by
  simp [earlier,Nat.sub_sub]

theorem advance (g : ready k x xs u) (p : pending d xs) :
    ∃v,turns ⟨4,u⟩ (29*d)=⟨4,v⟩ ∧ ready k x (xs.map (earlier d)) v := by
  induction d generalizing xs u with
  | zero =>
    have h : earlier 0=id := by funext e;rfl
    rw [h,List.map_id_fun]
    exact ⟨_,rfl,g⟩
  | succ d ih =>
    have h : pending 1 xs := fun e a => Nat.le_trans (by omega) (p e a)
    obtain ⟨v,y,a⟩ := quiet g h
    have w : pending d (xs.map (earlier 1)) := by
      intro e b
      obtain ⟨z,l,rfl⟩ := List.mem_map.mp b
      have := p z l
      change d≤z.date-1
      omega
    obtain ⟨r,j,s⟩ := ih a w
    simp only [List.map_map,Function.comp_def,shift,Nat.one_add] at s
    rw [show 29*(d+1)=29+29*d by omega,turns.add,y]
    exact ⟨r,j,s⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
