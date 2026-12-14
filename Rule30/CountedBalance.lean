import Rule30.CountedPatch

/-!
Timing a short and a long counter for the same receiver. Seven more
60-tick flights and 12 more ticks of terminal conversion replace two
swap01 instructions. Both runs meet at the same site on the same tick.
-/
namespace Rule30.Counted
open Packet Packet.Machine TritLatch Watched.Control.Twelve
open Watched.Gates (Op result)

def turns (n : Nat) (b : Bool) := if b then n+8 else n+1
def lead (b : Bool) : Commands := if b then [] else [0,0]
def sync (n : Nat) := 60*n+564

def launch (n : Nat) (b : Bool) (u : Commands) (x : Nat) : Layout :=
  ⟨turns n b,b,x,lead b++u⟩

def actual (p : Layout) := (code (fun _ => p)).row []

theorem identity (b : Bool) (s : Fin 3) : trit.execute s (lead b)=s := by
  revert b s
  decide

theorem rendezvous (n : Nat) (b : Bool) :
    time (turns n b) b+216*(lead b).length=sync n := by
  cases b <;> simp only [turns,lead,delay,time,sync,Bool.false_eq_true,if_false,
    if_true,List.length_cons,List.length_nil] <;> omega

theorem length (n : Nat) (b : Bool) (u : Commands) (x : Nat) :
    (launch n b u x).duration=sync n+216*u.length := by
  simp only [Layout.duration,Layout.flight,launch,List.length_append]
  have a := rendezvous n b
  omega

theorem common_head (n : Nat) (b : Bool) (u : Commands) (x : Nat) :
    (launch n b u x).head=origin u.length-sync n+326*((lead b).length:Int) := by
  rw [Layout.span,length]
  simp only [launch,List.length_append,origin]
  omega

theorem same_receiver (n : Nat) (b c : Bool) (u v : Commands) (x y : Nat)
    (eq : u.length=v.length) (i : Int) (hi : i≤ -↑(sync n+216*u.length:Nat)) :
    actual (launch n b u x) i = actual (launch n c v y) i := by
  have left (z : Bool) (s : Commands) (p : Nat) :
      Controller (actual (launch n z s p)) (sync n+216*s.length) 0 := by
    rw [←length n z s p]
    exact controller (fun _ => launch n z s p) []
  have k := left c v y
  rw [←eq] at k
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -↑(sync n+216*u.length:Nat)-j :=
    ⟨(-↑(sync n+216*u.length:Nat)-i).toNat,by omega⟩
  exact (left b u x j).trans (k j).symm

variable {n x : Nat} {b a c q : Bool} {g : Op} {u : Commands}

theorem positive (n : Nat) (b : Bool) : ∃ k,turns n b=k+1 := by
  exact ⟨turns n b-1,by cases b <;> simp [turns] <;> omega⟩

theorem loaded (n : Nat) (b : Bool) (u : Commands) (h : Cargo.present x g a c) :
    let p := launch n b u x
    trit.Ready (run p.raw p.flight) (p.head+p.flight) (decode b (result g a c)) (future p.cmd) := by
  dsimp only
  have e := (launch n b u x).waiting
  obtain ⟨k,eq⟩ := positive n b
  unfold Layout.flight
  rw [show (launch n b u x).turns=k+1 from eq] at e ⊢
  exact e.launch h

theorem arrive (n : Nat) (b : Bool) (u : Commands) (h : Cargo.present x g a c) :
    trit.Ready (run (launch n b u x).raw (sync n)) (origin u.length)
      (decode b (result g a c)) (future u) := by
  have ready := loaded n b u h
  dsimp only at ready
  rw [show future (launch n b u x).cmd = stream (lead b) (future u) from
    stream_append _ _ _] at ready
  have e := ready.execute trit_valid
  have pos : trit.position ((launch n b u x).head+(launch n b u x).flight)
      (lead b).length=origin u.length := by
    rw [Layout.flight,Layout.aligned]
    change origin (lead b++u).length+↑(lead b).length*((216:Int)-326)=_
    rw [show (216:Int)-326= -110 by decide,origin,origin,List.length_append]
    omega
  rw [←run_add,identity,pos,show trit.ticks=216 by rfl,
    show (launch n b u x).flight+216*(lead b).length=sync n from rendezvous n b] at e
  exact e

/-- Each checkpoint is present on the actual detector orbit. -/
theorem checkpoint (n : Nat) (b : Bool) (u : Commands) (h : Cargo.present x g a c)
    (k : Nat) (hk : k≤u.length) :
    Has (run (actual (launch n b u x)) (sync n+216*k)) (origin (u.length-k))
      16 (trit.state (trit.advance (decode b (result g a c)) (future u) k)) := by
  have v := ((arrive n b u h).run trit_valid k).reg
  have pos : trit.position (origin u.length) k=origin (u.length-k) := by
    change origin u.length+↑k*((216:Int)-326)=_
    rw [show (216:Int)-326= -110 by decide,origin,origin]
    omega
  rw [show trit.ticks=216 by rfl,←run_add,pos] at v
  have p : Same (actual (launch n b u x)) (launch n b u x).raw (sync n+216*u.length) := by
    rw [←length n b u x]
    exact packet_side (fun _ => launch n b u x) []
  have same := p.run (t:=sync n+216*k) (by omega)
  intro i hi
  rw [same _ (by unfold origin;omega)]
  exact v i hi

theorem synchronized (n : Nat) (b : Bool) (u : Commands)
    (room : 784+60*n ≤ 110*u.length) (h : Cargo.present x g a c)
    (accept : trit.execute (decode b (result g a c)) u=stateBit q) (t : Nat) :
    let stop := sync n+216*u.length+21
    pulse.fires (run (actual (launch n b u x)) t) ↔ stop≤t ∧ (t-stop)%17=0 ∧ q=true := by
  have far : 221 ≤ (launch n b u x).head := by rw [common_head,origin,sync];omega
  have ans : trit.execute (decode b (result g a c)) (launch n b u x).cmd=stateBit q := by
    rw [launch,execute_append,identity]
    exact accept
  dsimp only
  rw [←length n b u x]
  exact live (fun _ => launch n b u x) [] far (Cargo.odd h) (loaded n b u h) ans t

end Rule30.Counted
